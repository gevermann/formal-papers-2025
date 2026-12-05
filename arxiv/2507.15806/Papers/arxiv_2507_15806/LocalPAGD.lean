module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Aritra Mitra, Lintao Ye,
   Vijay Gupta, "Power-Constrained Policy Gradient Methods for LQR", arXiv:2507.15806,
   https://arxiv.org/abs/2507.15806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15806.GlobalPAGD

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locally Constrained Smooth Polyak–Łojasiewicz Convergence of PAGD

This module formalizes in Lean with standard axioms the locally constrained convergence theory of
Power-Allocated Gradient Descent (`PAGD`) under Constant-then-Geometric (`CtG`) power allocation,
covering almost-surely bounded channel noise, sublevel sets, local $(L, D)$-smoothness, almost-sure
sublevel invariance, expected last-iterate suboptimality bounds, and a domain-relativized master
theorem directly applicable to stabilizing feedback domains in the Linear Quadratic Regulator.

## Main declarations

* `Papers.arxiv_2507_15806.IsAlmostSurelyBoundedNoise`: almost-sure channel noise norm bound
  $\|n_t\| \le \Delta$ ($0 \le t < T$), with `isAlmostSurelyBoundedNoise_iff_prob_eq_one` and
  `isAlmostSurelyBoundedNoise_rademacherNoise`.
* `Papers.arxiv_2507_15806.sublevelSet`, `Papers.arxiv_2507_15806.IsLocallySmoothOn`:
  sublevel set $\mathcal{X} = \{x : f(x) \le v\}$, local $(L, D)$-smoothness, quadratic descent
  (`IsLocallySmoothOn.descent_le`), closedness (`IsLocallySmoothOn.isClosed_sublevelSet`), and
  `pl_le_localSmooth_of_exists_ne`.
* `Papers.arxiv_2507_15806.localPowerLowerBoundSq`,
  `Papers.arxiv_2507_15806.localPowerLowerBound`: threshold
  $\sigma_{\mathrm{lb}}^2 = G^2 \Delta^2 \max(\eta^2 / (D - G\eta)^2, 2 / (\mu v))$.
* `Papers.arxiv_2507_15806.local_pagd_pathwise_mem`,
  `Papers.arxiv_2507_15806.local_pagd_on_domain`, `Papers.arxiv_2507_15806.thm_local_pagd`,
  `Papers.arxiv_2507_15806.thm_local_pagd_prob_mem_sublevelSet_eq_one`,
  `Papers.arxiv_2507_15806.thm_local_pagd_avg_encode_power_le`: pathwise and almost-sure sublevel
  invariance, transmit-power bound, and sharp expected last-iterate suboptimality bound.
* `Papers.arxiv_2507_15806.counterexample_local_pagd_unsquared_bound`: scalar quadratic witness
  showing that omitting the square on the geometric-phase sum violates the bound.

## Source correspondence

* `arXiv:2507.15806v1`, Assumption 2: `IsAlmostSurelyBoundedNoise`,
  `prob_norm_le_eq_one_iff`, `isAlmostSurelyBoundedNoise_iff_prob_eq_one`,
  `isAlmostSurelyBoundedNoise_rademacherNoise`.
* `arXiv:2507.15806v1`, Definition 1: `sublevelSet`, `IsLocallySmoothOn`,
  `IsSmoothObjective.isLocallySmoothOn`, `IsLocallySmoothOn.descent_le`,
  `IsLocallySmoothOn.abs_sub_sub_inner_le`, `IsLocallySmoothOn.isClosed_sublevelSet`,
  `pl_le_localSmooth_of_exists_ne`.
* `arXiv:2507.15806v1`, Section III-B, Theorem 5 (see `README.md` Formalization Notes for the
  restored square exponent and finite-horizon invariance): `localPowerLowerBoundSq`,
  `localPowerLowerBound`, `local_pagd_pathwise_mem`, `local_pagd_on_domain`, `thm_local_pagd`,
  `thm_local_pagd_prob_mem_sublevelSet_eq_one`, `thm_local_pagd_avg_encode_power_le`,
  `counterexample_local_pagd_unsquared_bound`.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2507_15806

/-! ### Almost-Surely Bounded Channel Noise -/

/-- Almost-sure channel noise norm bound $\|n_t\| \le \Delta$ ($\Delta \ge 0$) for $0 \le t < T$. -/
def IsAlmostSurelyBoundedNoise (d T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ t < T, ∀ᵐ ω ∂μP, ‖noise t ω‖ ≤ Δ
/-- Unfolding identity for `IsAlmostSurelyBoundedNoise`. -/
theorem isAlmostSurelyBoundedNoise_def (d T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Δ : ℝ) :
    IsAlmostSurelyBoundedNoise d T μP noise Δ = (0 ≤ Δ ∧ ∀ t < T, ∀ᵐ ω ∂μP, ‖noise t ω‖ ≤ Δ) := rfl

section BoundedNoiseProps
variable {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
  {noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Δ Δ' : ℝ}
/-- Equivalence unfolding `IsAlmostSurelyBoundedNoise`. -/
@[simp, grind =] theorem isAlmostSurelyBoundedNoise_iff :
    IsAlmostSurelyBoundedNoise d T μP noise Δ ↔ 0 ≤ Δ ∧ ∀ t < T, ∀ᵐ ω ∂μP, ‖noise t ω‖ ≤ Δ :=
  Iff.rfl
/-- Nonnegativity $\Delta \ge 0$ under `IsAlmostSurelyBoundedNoise`. -/
theorem IsAlmostSurelyBoundedNoise.nonneg (h : IsAlmostSurelyBoundedNoise d T μP noise Δ) :
    0 ≤ Δ := h.1
/-- Almost-everywhere bound $\|n_t(\omega)\| \le \Delta$ at time $t < T$. -/
theorem IsAlmostSurelyBoundedNoise.ae_norm_le (h : IsAlmostSurelyBoundedNoise d T μP noise Δ)
    {t : ℕ} (ht : t < T) : ∀ᵐ ω ∂μP, ‖noise t ω‖ ≤ Δ := h.2 t ht
/-- Joint almost-sure boundedness across the entire finite horizon $0 \le t < T$. -/
theorem IsAlmostSurelyBoundedNoise.ae_forall_lt (h : IsAlmostSurelyBoundedNoise d T μP noise Δ) :
    ∀ᵐ ω ∂μP, ∀ t < T, ‖noise t ω‖ ≤ Δ := by
  simpa only [Set.mem_Iio] using
    (ae_ball_iff (Set.to_countable (Set.Iio T))).mpr fun t ht ↦ h.2 t ht
/-- Monotonicity of `IsAlmostSurelyBoundedNoise` in $T' \le T$ and $\Delta \le \Delta'$. -/
theorem IsAlmostSurelyBoundedNoise.mono {T' : ℕ} (h : IsAlmostSurelyBoundedNoise d T μP noise Δ)
    (hT : T' ≤ T) (hΔ : Δ ≤ Δ') : IsAlmostSurelyBoundedNoise d T' μP noise Δ' :=
  ⟨h.1.trans hΔ, fun t ht ↦ by filter_upwards [h.2 t (ht.trans_le hT)] with _ hω using hω.trans hΔ⟩

private lemma prob_eq_one_of_ae {p : Ω → Prop} [IsProbabilityMeasure μP] (h : ∀ᵐ ω ∂μP, p ω) :
    μP {ω | p ω} = 1 := by
  have hc : μP {ω | p ω}ᶜ = 0 := ae_iff.mp h
  exact le_antisymm prob_le_one
    (by simpa [hc] using measure_univ_le_add_compl (μ := μP) (s := {ω | p ω}))

/-- Under a probability measure, for an a.e.-measurable random vector $N$, probability one
$\mu_P(\{\omega : \|N(\omega)\| \le \Delta\}) = 1$ is equivalent to $\forall^{\mathrm{ae}} \omega,
\|N(\omega)\| \le \Delta$. -/
theorem prob_norm_le_eq_one_iff [IsProbabilityMeasure μP]
    {N : Ω → EuclideanSpace ℝ (Fin d)} (hN : AEMeasurable N μP) :
    μP {ω | ‖N ω‖ ≤ Δ} = 1 ↔ ∀ᵐ ω ∂μP, ‖N ω‖ ≤ Δ := by
  refine ⟨fun h1 ↦ ?_, prob_eq_one_of_ae⟩
  have hms : MeasurableSet {ω | ‖hN.mk N ω‖ ≤ Δ} :=
    measurableSet_Iic.preimage (continuous_norm.measurable.comp hN.measurable_mk)
  have heq : ({ω | ‖hN.mk N ω‖ ≤ Δ} : Set Ω) =ᵐ[μP] {ω | ‖N ω‖ ≤ Δ} := by
    filter_upwards [hN.ae_eq_mk] with ω hω; simp [hω]
  rw [ae_iff]; change μP {ω | ‖N ω‖ ≤ Δ}ᶜ = 0
  rw [measure_compl₀ (hms.nullMeasurableSet.congr heq) (measure_ne_top μP _), measure_univ, h1,
    tsub_self]

/-- Characterization of `IsAlmostSurelyBoundedNoise` via literal probability-one events
$\mu_P(\{\omega : \|n_t(\omega)\| \le \Delta\}) = 1$ for a.e.-measurable noise vectors. -/
theorem isAlmostSurelyBoundedNoise_iff_prob_eq_one [IsProbabilityMeasure μP]
    (hmeas : ∀ t < T, AEMeasurable (noise t) μP) :
    IsAlmostSurelyBoundedNoise d T μP noise Δ ↔ 0 ≤ Δ ∧ ∀ t < T, μP {ω | ‖noise t ω‖ ≤ Δ} = 1 :=
  and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ (prob_norm_le_eq_one_iff (hmeas t ht)).symm
/-- Symmetric vector Rademacher noise `rademacherNoise d v₀` is bounded a.s. by `‖v₀‖`. -/
theorem isAlmostSurelyBoundedNoise_rademacherNoise (d T : ℕ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    IsAlmostSurelyBoundedNoise d T rademacherMeasure (rademacherNoise d v₀) ‖v₀‖ :=
  ⟨norm_nonneg v₀, fun t _ ↦ Eventually.of_forall fun ω ↦ (norm_rademacherNoise d v₀ t ω).le⟩
/-- Symmetric vector Rademacher noise `rademacherNoise d v₀` is bounded a.s. by
$\Delta \ge \|v_0\|$. -/
theorem isAlmostSurelyBoundedNoise_rademacherNoise_of_le (d T : ℕ)
    (v₀ : EuclideanSpace ℝ (Fin d)) {Δ : ℝ} (hΔ : ‖v₀‖ ≤ Δ) :
    IsAlmostSurelyBoundedNoise d T rademacherMeasure (rademacherNoise d v₀) Δ :=
  (isAlmostSurelyBoundedNoise_rademacherNoise d T v₀).mono le_rfl hΔ
end BoundedNoiseProps

/-! ### Sublevel Sets and Local `(L, D)`-Smoothness -/

/-- Sublevel set $\mathcal{X} = \{x \in \mathbb{R}^d : f(x) \le v\}$ at threshold $v$. -/
def sublevelSet (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | f x ≤ v}
/-- Unfolding identity for `sublevelSet`. -/
theorem sublevelSet_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ) :
    sublevelSet d f v = {x | f x ≤ v} := rfl
/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =] theorem mem_sublevelSet_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ} {x : EuclideanSpace ℝ (Fin d)} : x ∈ sublevelSet d f v ↔ f x ≤ v := Iff.rfl

/-- Local $(L, D)$-smoothness ($L > 0$, $D > 0$) of $f$ with gradient `grad` over a subset
$\mathcal{X} \subseteq \mathbb{R}^d$: `f` has Fréchet gradient `grad y` at every point $y$ within
distance $D$ of $\mathcal{X}$, and $\|\nabla f(x) - \nabla f(y)\| \le L \|x - y\|$ whenever
$x \in \mathcal{X}$ and $\|y - x\| \le D$. Requiring differentiability only on the closed
$D$-neighborhood of $\mathcal{X}$ accommodates objectives such as the LQR cost that are smooth only
on an open stability domain containing that neighborhood. -/
def IsLocallySmoothOn (d : ℕ) (L D : ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < L ∧ 0 < D ∧
    (∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ ≤ D → HasFDerivAt f (innerSL ℝ (grad y)) y) ∧
    ∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ ≤ D → ‖grad x - grad y‖ ≤ L * ‖x - y‖
/-- Unfolding identity for `IsLocallySmoothOn`. -/
theorem isLocallySmoothOn_def (d : ℕ) (L D : ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsLocallySmoothOn d L D X f grad = (0 < L ∧ 0 < D ∧
      (∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ ≤ D →
        HasFDerivAt f (innerSL ℝ (grad y)) y) ∧
      ∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ ≤ D → ‖grad x - grad y‖ ≤ L * ‖x - y‖) :=
  rfl

section LocalSmoothProps
variable {d : ℕ} {L D μ v : ℝ} {X X' S : Set (EuclideanSpace ℝ (Fin d))}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Equivalence unfolding `IsLocallySmoothOn`. -/
@[simp, grind =] theorem isLocallySmoothOn_iff :
    IsLocallySmoothOn d L D X f grad ↔ 0 < L ∧ 0 < D ∧
      (∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ ≤ D →
        HasFDerivAt f (innerSL ℝ (grad y)) y) ∧
      ∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ ≤ D → ‖grad x - grad y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl
/-- Global $L$-smoothness (`IsSmoothObjective`) implies local $(L, D)$-smoothness for $D > 0$. -/
theorem IsSmoothObjective.isLocallySmoothOn (hs : IsSmoothObjective d L f grad) (hD : 0 < D)
    (X : Set (EuclideanSpace ℝ (Fin d))) : IsLocallySmoothOn d L D X f grad :=
  ⟨hs.1, hD, fun _ _ y _ ↦ hs.2.1 y, fun x _ y _ ↦ hs.2.2 x y⟩
/-- Restriction of `IsLocallySmoothOn` to a subset `X' ⊆ X`. -/
theorem IsLocallySmoothOn.mono_set (hs : IsLocallySmoothOn d L D X f grad) (hsub : X' ⊆ X) :
    IsLocallySmoothOn d L D X' f grad :=
  ⟨hs.1, hs.2.1, fun x hx ↦ hs.2.2.1 x (hsub hx), fun x hx ↦ hs.2.2.2 x (hsub hx)⟩
/-- Fréchet differentiability of `f` at every `x ∈ X` under `IsLocallySmoothOn`. -/
theorem IsLocallySmoothOn.hasFDerivAt_of_mem (hs : IsLocallySmoothOn d L D X f grad)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) : HasFDerivAt f (innerSL ℝ (grad x)) x :=
  hs.2.2.1 x hx x (by simp [hs.2.1.le])

/-- Local quadratic smoothness sandwich $|f(y) - f(x) - \langle \nabla f(x), y - x\rangle| \le
\frac{L}{2}\|y - x\|^2$ for $x \in \mathcal{X}$ and $\|y - x\| \le D$. -/
theorem IsLocallySmoothOn.abs_sub_sub_inner_le (hs : IsLocallySmoothOn d L D X f grad)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : ‖y - x‖ ≤ D) :
    |f y - f x - ⟪grad x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) - f x - t * ⟪grad x, y - x⟫
  let c : ℝ := L * ‖y - x‖ ^ 2
  have hzt_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖(x + t • (y - x)) - x‖ ≤ D := fun t ht ↦ by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hy)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪grad (x + t • (y - x)) - grad x, y - x⟫ t := fun t ht ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hfcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
        ⟪grad (x + t • (y - x)), y - x⟫ t := by
      simpa [Function.comp_def] using (hs.2.2.1 x hx _ (hzt_le t ht)).comp_hasDerivAt t hpath
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪grad x, y - x⟫) ⟪grad x, y - x⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪grad x, y - x⟫
    rw [inner_sub_left]; exact (hfcomp.sub_const (f x)).sub hlin
  have hφ_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖⟪grad (x + t • (y - x)) - grad x, y - x⟫‖ ≤ c * t :=
    fun t ht ↦ by
      have ht' := Ico_subset_Icc_self ht
      have hlip := hs.2.2.2 x hx (x + t • (y - x)) (hzt_le t ht')
      have hnorm : ‖x - (x + t • (y - x))‖ = t * ‖y - x‖ := by
        rw [norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.1]
      rw [Real.norm_eq_abs]
      calc |⟪grad (x + t • (y - x)) - grad x, y - x⟫|
          ≤ ‖grad (x + t • (y - x)) - grad x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
        _ = ‖grad x - grad (x + t • (y - x))‖ * ‖y - x‖ := by rw [norm_sub_rev]
        _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (hnorm ▸ hlip) (norm_nonneg _)
        _ = c * t := by dsimp only [c]; ring
  have hquad_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c / 2 * s ^ 2) (c * t) t := fun t ↦ by
    have hsq := (hasDerivAt_pow 2 t).const_mul (c / 2)
    rwa [show c / 2 * ((2 : ℕ) * t ^ (2 - 1)) = c * t by norm_num; ring] at hsq
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ] : ‖φ 0‖ ≤ c / 2 * (0 : ℝ) ^ 2) hquad_deriv hφ_bound (right_mem_Icc.mpr zero_le_one)
  simpa [φ, c, Real.norm_eq_abs, div_mul_eq_mul_div] using hfence

/-- Local quadratic descent upper bound $f(y) \le f(x) + \langle \nabla f(x), y - x \rangle +
\frac{L}{2}\|y - x\|^2$ for $x \in \mathcal{X}$ and $\|y - x\| \le D$. -/
theorem IsLocallySmoothOn.descent_le (hs : IsLocallySmoothOn d L D X f grad)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : ‖y - x‖ ≤ D) :
    f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  linarith [(abs_le.mp (hs.abs_sub_sub_inner_le hx hy)).2]
/-- Continuity of `f` restricted to `X` under `IsLocallySmoothOn`. -/
theorem IsLocallySmoothOn.continuousOn_obj (hs : IsLocallySmoothOn d L D X f grad) :
    ContinuousOn f X := fun _ hx ↦ (hs.hasFDerivAt_of_mem hx).continuousAt.continuousWithinAt
/-- Continuity of `grad` restricted to `X` under `IsLocallySmoothOn`. -/
theorem IsLocallySmoothOn.continuousOn_grad (hs : IsLocallySmoothOn d L D X f grad) :
    ContinuousOn grad X := by
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hL1 : 0 < L + 1 := by linarith [hs.1]
  refine ⟨min D (ε / (L + 1)), lt_min hs.2.1 (div_pos hε hL1), fun y _ hdist ↦ ?_⟩
  have hyD : ‖y - x‖ ≤ D := (dist_eq_norm y x ▸ lt_of_lt_of_le hdist (min_le_left _ _)).le
  have hyε : ‖x - y‖ < ε / (L + 1) := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact lt_of_lt_of_le hdist (min_le_right _ _)
  rw [dist_eq_norm, norm_sub_rev]
  exact (hs.2.2.2 x hx y hyD).trans_lt
    ((by nlinarith [norm_nonneg (x - y)] : L * ‖x - y‖ ≤ (L + 1) * ‖x - y‖).trans_lt
      ((mul_lt_mul_of_pos_left hyε hL1).trans_eq (mul_div_cancel₀ ε hL1.ne')))

/-- Whenever `X = {x ∈ S | f x ≤ v}` and `S` contains the closed `D`-neighborhood of `X`,
`IsLocallySmoothOn d L D X f grad` implies that `X` is closed in $\mathbb{R}^d$. -/
theorem IsLocallySmoothOn.isClosed_of_mem_iff (hs : IsLocallySmoothOn d L D X f grad)
    (hX : ∀ x, x ∈ X ↔ x ∈ S ∧ f x ≤ v) (hSD : ∀ x ∈ X, ∀ y, ‖y - x‖ ≤ D → y ∈ S) : IsClosed X := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  obtain ⟨x₀, hx₀, hdist⟩ := Metric.mem_closure_iff.mp hz D hs.2.1
  have hzx₀ : ‖z - x₀‖ ≤ D := (dist_eq_norm z x₀ ▸ hdist).le
  have hcont : ContinuousAt f z := (hs.2.2.1 x₀ hx₀ z hzx₀).continuousAt
  refine (hX z).mpr ⟨hSD x₀ hx₀ z hzx₀, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  obtain ⟨w, hw_near, hwX⟩ := mem_closure_iff_nhds.mp hz _ (Metric.tendsto_nhds.mp hcont ε hε)
  rw [Set.mem_ofPred_eq, Real.dist_eq] at hw_near
  linarith [((hX w).mp hwX).2, (abs_lt.mp hw_near).1]

/-- Under `IsLocallySmoothOn d L D (sublevelSet d f v) f grad`, `sublevelSet d f v` is closed. -/
theorem IsLocallySmoothOn.isClosed_sublevelSet
    (hs : IsLocallySmoothOn d L D (sublevelSet d f v) f grad) : IsClosed (sublevelSet d f v) :=
  hs.isClosed_of_mem_iff (S := univ) (v := v) (fun x ↦ by simp) (fun _ _ _ _ ↦ mem_univ _)

private lemma grad_eq_zero_of_hasFDerivAt_of_isMinOn_univ {x₀ : EuclideanSpace ℝ (Fin d)}
    (hd : HasFDerivAt f (innerSL ℝ (grad x₀)) x₀) (hmin : IsMinOn f univ x₀) : grad x₀ = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (x₀ + t • grad x₀)
  have hloc : IsLocalMin φ 0 :=
    Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (x₀ + t • grad x₀))
  have hpath : HasDerivAt (fun t : ℝ ↦ x₀ + t • grad x₀) (grad x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (grad x₀)).const_add x₀
  have hf0 : HasFDerivAt f (innerSL ℝ (grad x₀)) (x₀ + (0 : ℝ) • grad x₀) := by
    simpa only [zero_smul, add_zero] using hd
  have hsq : ‖grad x₀‖ ^ 2 = 0 := hloc.hasDerivAt_eq_zero
    (by simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hf0.comp_hasDerivAt 0 hpath)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma exists_min_and_near_sublevel_of_ne {x_star w : EuclideanSpace ℝ (Fin d)}
    (hv : f x_star < v) (hmin : IsMinOn f univ x_star)
    (hsmooth : IsLocallySmoothOn d L D (sublevelSet d f v) f grad) (hw_ne : f w ≠ f x_star) :
    ∃ m₀ ∈ sublevelSet d f v, ∃ z ∈ sublevelSet d f v,
      f m₀ = f x_star ∧ ‖z - m₀‖ ≤ D ∧ f z ≠ f x_star := by
  let M : Set (EuclideanSpace ℝ (Fin d)) := {x | f x = f x_star}
  have hM_sub : M ⊆ sublevelSet d f v := fun x hx ↦ mem_sublevelSet_iff.mpr (hx.trans_lt hv).le
  have hM_closed : IsClosed M := by
    refine isClosed_of_closure_subset fun z hz ↦ ?_
    obtain ⟨m, hmM, hdist⟩ := Metric.mem_closure_iff.mp hz D hsmooth.2.1
    have hzm : ‖z - m‖ ≤ D := (dist_eq_norm z m ▸ hdist).le
    have hcont : ContinuousAt f z := (hsmooth.2.2.1 m (hM_sub hmM) z hzm).continuousAt
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (isMinOn_iff.mp hmin z (mem_univ z))
    obtain ⟨u, hu_near, huM⟩ := mem_closure_iff_nhds.mp hz _ (Metric.tendsto_nhds.mp hcont ε hε)
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hu_near
    have hu_eq : f u = f x_star := huM; linarith [(abs_lt.mp hu_near).1]
  have hnot_open : ¬ IsOpen M := fun hopen ↦ by
    obtain ⟨z, _, hzM, hzMc⟩ := isPreconnected_univ M Mᶜ hopen hM_closed.isOpen_compl
      (fun x _ ↦ em (x ∈ M)) ⟨x_star, mem_univ _, rfl⟩ ⟨w, mem_univ _, hw_ne⟩
    exact hzMc hzM
  rw [isOpen_iff_mem_nhds] at hnot_open; push Not at hnot_open
  obtain ⟨m₀, hm₀M, hm₀_nhds⟩ := hnot_open
  have hm₀X : m₀ ∈ sublevelSet d f v := hM_sub hm₀M; have hfm₀ : f m₀ = f x_star := hm₀M
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (hsmooth.hasFDerivAt_of_mem hm₀X).continuousAt (v - f x_star) (sub_pos.mpr hv)
  let r : ℝ := min (D / 2) δ₁; have hr_pos : 0 < r := lt_min (half_pos hsmooth.2.1) hδ₁_pos
  have hnot_sub : ¬ Metric.ball m₀ r ⊆ M := fun hsub ↦
    hm₀_nhds (Filter.mem_of_superset (Metric.ball_mem_nhds m₀ hr_pos) hsub)
  rw [Set.not_subset] at hnot_sub; obtain ⟨z, hz_ball, hz_notM⟩ := hnot_sub
  have hzm₀_lt : ‖z - m₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  have hdist_f := hδ₁ (by rw [dist_eq_norm]; exact lt_of_lt_of_le hzm₀_lt (min_le_right _ _))
  rw [Real.dist_eq, hfm₀] at hdist_f
  exact ⟨m₀, hm₀X, z, mem_sublevelSet_iff.mpr (by linarith [(abs_lt.mp hdist_f).2]), hfm₀,
    (hzm₀_lt.le.trans (min_le_left _ _)).trans (by linarith [hsmooth.2.1]), hz_notM⟩

/-- On $\mathbb{R}^d$, if $f(x^\star) < v$, $x^\star$ globally minimizes $f$, $f$ is locally
$(L, D)$-smooth and $\mu$-PL on `sublevelSet d f v`, and `sublevelSet d f v` contains a point not
minimizing $f$, then $\mu \le L$. -/
theorem pl_le_localSmooth_of_exists_ne {x_star : EuclideanSpace ℝ (Fin d)}
    (hv : f x_star < v) (hmin : IsMinOn f univ x_star)
    (hsmooth : IsLocallySmoothOn d L D (sublevelSet d f v) f grad)
    (hPL : SatisfiesPL d μ (f x_star) (sublevelSet d f v) f grad)
    (hne : ∃ w ∈ sublevelSet d f v, f w ≠ f x_star) : μ ≤ L := by
  obtain ⟨w, _, hw_ne⟩ := hne
  obtain ⟨m₀, hm₀X, z, hzX, hfm₀, hzm₀_D, hz_notM⟩ :=
    exists_min_and_near_sublevel_of_ne hv hmin hsmooth hw_ne
  have hmin_m₀ : IsMinOn f univ m₀ :=
    isMinOn_iff.mpr fun x hx ↦ hfm₀.symm ▸ isMinOn_iff.mp hmin x hx
  have hgrad_m₀ : grad m₀ = 0 :=
    grad_eq_zero_of_hasFDerivAt_of_isMinOn_univ (hsmooth.hasFDerivAt_of_mem hm₀X) hmin_m₀
  have hL := hsmooth.1
  have hgrad_z : ‖grad z‖ ≤ L * D := by
    have hlip := hsmooth.2.2.2 m₀ hm₀X z hzm₀_D
    rw [hgrad_m₀, zero_sub, norm_neg, norm_sub_rev] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hzm₀_D hL.le)
  let y : EuclideanSpace ℝ (Fin d) := z - (1 / L) • grad z
  have hyz : ‖y - z‖ ≤ D := by
    rw [show y - z = -((1 / L) • grad z) by dsimp only [y]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (one_div_pos.mpr hL).le]
    exact (mul_le_mul_of_nonneg_left hgrad_z (one_div_pos.mpr hL).le).trans_eq (by field_simp)
  have hdesc := hsmooth.descent_le hzX hyz
  rw [show y - z = -((1 / L) • grad z) by dsimp only [y]; abel, inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg (one_div_pos.mpr hL).le, mul_pow] at hdesc
  have hcomb : -(1 / L * ‖grad z‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖grad z‖ ^ 2) =
      -(1 / (2 * L)) * ‖grad z‖ ^ 2 := by field_simp; ring
  have hdiv : 1 / (2 * L) * ‖grad z‖ ^ 2 ≤ f z - f x_star := by
    linarith [isMinOn_iff.mp hmin y (mem_univ y)]
  have h2L : 0 < 2 * L := by positivity
  have hgrad_sq : ‖grad z‖ ^ 2 ≤ 2 * L * (f z - f x_star) := by
    have hm := mul_le_mul_of_nonneg_left hdiv h2L.le
    rwa [← mul_assoc, mul_one_div_cancel h2L.ne', one_mul] at hm
  have hpos_gap : 0 < f z - f x_star :=
    sub_pos.mpr (lt_of_le_of_ne (isMinOn_iff.mp hmin z (mem_univ z)) (Ne.symm hz_notM))
  nlinarith [hPL.two_mul_sub_le_norm_sq hzX]
end LocalSmoothProps

/-! ### Local Transmission Power Lower Bound -/

/-- Squared transmission amplitude lower bound
$\sigma_{\mathrm{lb}}^2 = G^2 \Delta^2 \max(\eta^2 / (D - G\eta)^2, 2 / (\mu v))$. -/
noncomputable def localPowerLowerBoundSq (G Δ η D μ v : ℝ) : ℝ :=
  G ^ 2 * Δ ^ 2 * max (η ^ 2 / (D - G * η) ^ 2) (2 / (μ * v))
/-- Unfolding identity for `localPowerLowerBoundSq`. -/
theorem localPowerLowerBoundSq_def (G Δ η D μ v : ℝ) :
    localPowerLowerBoundSq G Δ η D μ v =
      G ^ 2 * Δ ^ 2 * max (η ^ 2 / (D - G * η) ^ 2) (2 / (μ * v)) := rfl
/-- At zero noise radius $\Delta = 0$, `localPowerLowerBoundSq` vanishes. -/
@[simp, grind =] theorem localPowerLowerBoundSq_zero_noise (G η D μ v : ℝ) :
    localPowerLowerBoundSq G 0 η D μ v = 0 := by simp [localPowerLowerBoundSq]
/-- Nonnegativity of `localPowerLowerBoundSq` for arbitrary parameters. -/
theorem localPowerLowerBoundSq_nonneg (G Δ η D μ v : ℝ) : 0 ≤ localPowerLowerBoundSq G Δ η D μ v :=
  mul_nonneg (mul_nonneg (sq_nonneg G) (sq_nonneg Δ))
    ((div_nonneg (sq_nonneg η) (sq_nonneg _)).trans (le_max_left _ _))
/-- Transmission amplitude lower bound $\sigma_{\mathrm{lb}} = \sqrt{\sigma_{\mathrm{lb}}^2}$. -/
noncomputable def localPowerLowerBound (G Δ η D μ v : ℝ) : ℝ :=
  √(localPowerLowerBoundSq G Δ η D μ v)
/-- Unfolding identity for `localPowerLowerBound`. -/
theorem localPowerLowerBound_def (G Δ η D μ v : ℝ) :
    localPowerLowerBound G Δ η D μ v = √(localPowerLowerBoundSq G Δ η D μ v) := rfl
/-- At zero noise radius $\Delta = 0$, `localPowerLowerBound` vanishes. -/
@[simp, grind =] theorem localPowerLowerBound_zero_noise (G η D μ v : ℝ) :
    localPowerLowerBound G 0 η D μ v = 0 := by simp [localPowerLowerBound]
/-- Nonnegativity of `localPowerLowerBound`. -/
theorem localPowerLowerBound_nonneg (G Δ η D μ v : ℝ) : 0 ≤ localPowerLowerBound G Δ η D μ v :=
  Real.sqrt_nonneg _
/-- Square identity `(localPowerLowerBound ...) ^ 2 = localPowerLowerBoundSq ...`. -/
@[simp, grind =] theorem sq_localPowerLowerBound (G Δ η D μ v : ℝ) :
    (localPowerLowerBound G Δ η D μ v) ^ 2 = localPowerLowerBoundSq G Δ η D μ v :=
  Real.sq_sqrt (localPowerLowerBoundSq_nonneg G Δ η D μ v)

/-! ### Pathwise Sublevel Invariance and Domain-Relativized Local Convergence -/

private lemma geom_weighted_sum_succ (r : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), r ^ (k - j) * b j =
      r * (∑ j ∈ Finset.range k, r ^ (k - 1 - j) * b j) + b k := by
  rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, one_mul]
  refine congrArg (· + b k) (Finset.sum_congr rfl fun x hx ↦ ?_)
  have := Finset.mem_range.mp hx
  rw [show k - x = (k - 1 - x) + 1 by omega, pow_succ', mul_assoc]

section LocalConvergence
variable {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
  {L D μ v G Δ η Pavg σ_N : ℝ} {X S : Set (EuclideanSpace ℝ (Fin d))}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x_star x₀ : EuclideanSpace ℝ (Fin d)} {noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma step_norm_le_D_of_lb {σ_t : ℝ} {x n_t : EuclideanSpace ℝ (Fin d)}
    (hG : 0 < G) (hΔ : 0 ≤ Δ) (hη0 : 0 < η) (hηDG : η < D / G) (hσ_pos : 0 < σ_t)
    (hσ_lb : localPowerLowerBound G Δ η D μ v ≤ σ_t) (hg : ‖grad x‖ ≤ G) (hn : ‖n_t‖ ≤ Δ) :
    ‖pagdStep d grad η G σ_t x n_t - x‖ ≤ D := by
  have hDG_pos : 0 < D - G * η := sub_pos.mpr ((lt_div_iff₀' hG).mp hηDG)
  have hdisp := norm_pagdStep_sub_le grad hη0.le hG hσ_pos x n_t
  have h1 : η * ‖grad x‖ ≤ G * η := by nlinarith
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · rw [le_antisymm hn (norm_nonneg _), mul_zero, add_zero] at hdisp; linarith
  · have hterm_sq : (G * Δ * η / (D - G * η)) ^ 2 ≤ localPowerLowerBoundSq G Δ η D μ v := by
      rw [localPowerLowerBoundSq_def, div_pow, mul_pow, mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hterm_pos : 0 < G * Δ * η / (D - G * η) := by positivity
    have hσ_ge : G * Δ * η / (D - G * η) ≤ σ_t :=
      (Real.sqrt_sq hterm_pos.le).symm.trans_le
        ((localPowerLowerBound_def G Δ η D μ v ▸ Real.sqrt_le_sqrt hterm_sq).trans hσ_lb)
    have h2 : (G * η / σ_t) * ‖n_t‖ ≤ D - G * η :=
      (mul_le_mul_of_nonneg_left hn (by positivity)).trans
        ((by ring : (G * η / σ_t) * Δ = (G * Δ * η) / σ_t).trans_le
          ((div_le_div_of_nonneg_left (by positivity) hterm_pos hσ_ge).trans_eq (by field_simp)))
    linarith

private lemma pagdFinIter_mem_and_sub_le_of_path {σ : Fin T → ℝ}
    {ns : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ x, x ∈ X ↔ x ∈ S ∧ f x ≤ v) (hSD : ∀ x ∈ X, ∀ y, ‖y - x‖ ≤ D → y ∈ S)
    (hv : 0 < v) (hsmooth : IsLocallySmoothOn d L D X f grad)
    (hPL : SatisfiesPL d μ (f x_star) X f grad) (hbdd : HasBoundedGradOn d G X grad)
    (hΔ : 0 ≤ Δ) (hη0 : 0 < η) (hη_ub : η < min (D / G) (1 / (4 * L))) (hμη : μ * η ≤ 1)
    (hσ_pos : ∀ t : Fin T, 0 < σ t) (hσ_lb : ∀ t : Fin T, localPowerLowerBound G Δ η D μ v ≤ σ t)
    (hx₀ : x₀ ∈ X) (hinit : f x_star + max (f x₀ - f x_star) (v / 4) ≤ v)
    (hns : ∀ t < T, ‖ns t‖ ≤ Δ) :
    let B := max (f x₀ - f x_star) (v / 4)
    ∀ t ≤ T, pagdFinIter d T grad η G σ x₀ ns t ∈ X ∧
      f (pagdFinIter d T grad η G σ x₀ ns t) - f x_star ≤ B := by
  intro B t ht; induction t with
  | zero => exact ⟨hx₀, le_max_left _ _⟩
  | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht; obtain ⟨hxt_X, hxt_B⟩ := ih ht_lt.le
      let tFin : Fin T := ⟨t, ht_lt⟩
      let xt := pagdFinIter d T grad η G σ x₀ ns t
      let xnext := pagdFinIter d T grad η G σ x₀ ns (t + 1)
      have hxnext_eq : xnext = pagdStep d grad η G (σ tFin) xt (ns t) :=
        pagdFinIter_succ_of_lt d T grad η G σ x₀ ns ht_lt
      have hL := hsmooth.1
      have hLη_le1 : L * η ≤ 1 := by
        have h4 : 4 * L * η < 1 :=
          (lt_div_iff₀' (by positivity : 0 < 4 * L)).mp (lt_of_lt_of_le hη_ub (min_le_right _ _))
        linarith [mul_pos hL hη0]
      have hdist : ‖xnext - xt‖ ≤ D := hxnext_eq ▸ step_norm_le_D_of_lb hbdd.1 hΔ hη0
        (lt_of_lt_of_le hη_ub (min_le_left _ _)) (hσ_pos tFin) (hσ_lb tFin) (hbdd.2 xt hxt_X)
        (hns t ht_lt)
      have hdesc := hsmooth.descent_le hxt_X hdist
      let g := grad xt; let e : EuclideanSpace ℝ (Fin d) := (G / σ tFin) • ns t
      have hdiff : xnext - xt = -(η • (g + e)) := by
        rw [hxnext_eq, pagdStep_eq grad η hbdd.1.ne' (hσ_pos tFin).ne']; dsimp only [g, e]; abel
      rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hη0.le, mul_pow] at hdesc
      have hquad_le : L / 2 * (η ^ 2 * ‖g + e‖ ^ 2) ≤ η / 2 * ‖g + e‖ ^ 2 :=
        (by ring : L / 2 * (η ^ 2 * ‖g + e‖ ^ 2) = (L * η) * (η * ‖g + e‖ ^ 2 / 2)).trans_le
          ((mul_le_mul_of_nonneg_right hLη_le1 (by positivity)).trans_eq (by ring))
      have hid : -(η * ⟪g, g + e⟫) + η / 2 * ‖g + e‖ ^ 2 =
          -(η / 2) * ‖g‖ ^ 2 + η / 2 * ‖e‖ ^ 2 := by
        rw [inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real]; ring
      have hstep_gap : f xnext - f x_star ≤ (1 - μ * η) * (f xt - f x_star) + η / 2 * ‖e‖ ^ 2 := by
        have : -(η / 2) * ‖g‖ ^ 2 ≤ -(μ * η) * (f xt - f x_star) := by
          nlinarith [hη0, hPL.two_mul_sub_le_norm_sq hxt_X]
        linarith
      have he_bound : η / 2 * ‖e‖ ^ 2 ≤ μ * η * B := by
        have hB_ge : v / 4 ≤ B := le_max_right _ _; have hμ : 0 < μ := hPL.1
        have he_norm : ‖e‖ ^ 2 = (G / σ tFin) ^ 2 * ‖ns t‖ ^ 2 := by
          dsimp only [e]
          rw [norm_smul, Real.norm_of_nonneg (div_pos hbdd.1 (hσ_pos tFin)).le, mul_pow]
        rcases hΔ.eq_or_lt with rfl | hΔ_pos
        · rw [he_norm, le_antisymm (hns t ht_lt) (norm_nonneg _), zero_pow two_ne_zero, mul_zero,
            mul_zero]; positivity
        · have hlb_sq : G ^ 2 * Δ ^ 2 * (2 / (μ * v)) ≤ (σ tFin) ^ 2 := by
            have h1 : G ^ 2 * Δ ^ 2 * (2 / (μ * v)) ≤ localPowerLowerBoundSq G Δ η D μ v :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
            have h2 := pow_le_pow_left₀ (localPowerLowerBound_nonneg _ _ _ _ _ _) (hσ_lb tFin) 2
            rw [sq_localPowerLowerBound] at h2; exact h1.trans h2
          have he_le : ‖e‖ ^ 2 ≤ μ * v / 2 := by
            rw [he_norm, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (hσ_pos tFin) 2)]
            have hmul1 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hns t ht_lt) 2) (sq_nonneg G)
            have hmv : 0 < μ * v := mul_pos hμ hv
            have hrw : (μ * v / 2) * (G ^ 2 * Δ ^ 2 * (2 / (μ * v))) = G ^ 2 * Δ ^ 2 := by
              field_simp
            exact hmul1.trans (hrw ▸ mul_le_mul_of_nonneg_left hlb_sq (by positivity))
          exact (mul_le_mul_of_nonneg_left he_le (by positivity)).trans
            ((by ring : η / 2 * (μ * v / 2) = μ * η * (v / 4)).trans_le
              (mul_le_mul_of_nonneg_left hB_ge (by positivity)))
      have hxnext_B : f xnext - f x_star ≤ B := by
        linarith [mul_le_mul_of_nonneg_left hxt_B (sub_nonneg.mpr hμη)]
      exact ⟨(hX xnext).mpr ⟨hSD xt hxt_X xnext hdist, by linarith⟩, hxnext_B⟩

/-- Deterministic pathwise sublevel invariance and step-length control: for any positive power
schedule satisfying $\sigma_{\mathrm{lb}} \le \sigma_t$ and any noise realization with
$\|n_t\| \le \Delta$ for $t < T$, every iterate $x_t$ ($t \le T$) remains in `X` and every step
($t < T$) has displacement at most `D`. -/
theorem local_pagd_pathwise_mem {σ : Fin T → ℝ} {ns : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ x, x ∈ X ↔ x ∈ S ∧ f x ≤ v) (hSD : ∀ x ∈ X, ∀ y, ‖y - x‖ ≤ D → y ∈ S)
    (hv : 0 < v) (hsmooth : IsLocallySmoothOn d L D X f grad)
    (hPL : SatisfiesPL d μ (f x_star) X f grad) (hbdd : HasBoundedGradOn d G X grad)
    (hΔ : 0 ≤ Δ) (hη0 : 0 < η) (hη_ub : η < min (D / G) (1 / (4 * L))) (hμη : μ * η ≤ 1)
    (hσ_pos : ∀ t : Fin T, 0 < σ t) (hσ_lb : ∀ t : Fin T, localPowerLowerBound G Δ η D μ v ≤ σ t)
    (hx₀ : x₀ ∈ X) (hinit : f x_star + max (f x₀ - f x_star) (v / 4) ≤ v)
    (hns : ∀ t < T, ‖ns t‖ ≤ Δ) :
    (∀ t ≤ T, pagdFinIter d T grad η G σ x₀ ns t ∈ X) ∧
      ∀ t < T, ‖pagdFinIter d T grad η G σ x₀ ns (t + 1) -
        pagdFinIter d T grad η G σ x₀ ns t‖ ≤ D := by
  have hmem := pagdFinIter_mem_and_sub_le_of_path hX hSD hv hsmooth hPL hbdd hΔ hη0 hη_ub hμη
    hσ_pos hσ_lb hx₀ hinit hns
  refine ⟨fun t ht ↦ (hmem t ht).1, fun t ht ↦ ?_⟩
  rw [pagdFinIter_succ_of_lt d T grad η G σ x₀ ns ht]
  exact step_norm_le_D_of_lb hbdd.1 hΔ hη0 (lt_of_lt_of_le hη_ub (min_le_left _ _))
    (hσ_pos ⟨t, ht⟩) (hσ_lb ⟨t, ht⟩) (hbdd.2 _ (hmem t ht.le).1) (hns t ht)

private lemma pagdFinIter_indicator_eq_of_forall_mem {σ : Fin T → ℝ}
    {ns : ℕ → EuclideanSpace ℝ (Fin d)}
    (hmem : ∀ t ≤ T, pagdFinIter d T grad η G σ x₀ ns t ∈ X) :
    ∀ t ≤ T, pagdFinIter d T (X.indicator grad) η G σ x₀ ns t =
      pagdFinIter d T grad η G σ x₀ ns t := by
  intro t ht; induction t with
  | zero => rfl
  | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      rw [pagdFinIter_succ_of_lt d T (X.indicator grad) η G σ x₀ ns ht_lt,
        pagdFinIter_succ_of_lt d T grad η G σ x₀ ns ht_lt, ih ht_lt.le,
        pagdStep_def, pagdStep_def, Set.indicator_of_mem (hmem t ht_lt.le) grad]

private lemma measurable_indicator_of_isClosed_of_continuousOn
    {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s : Set α} {g : α → β} (hs : IsClosed s) (hg : ContinuousOn g s) :
    Measurable (s.indicator g) := by
  classical
  refine measurable_of_isOpen fun V hV ↦ ?_
  obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hg V hV
  have hpre : s.indicator g ⁻¹' V = (U ∩ s) ∪ (sᶜ ∩ (fun _ : α ↦ (0 : β)) ⁻¹' V) := by
    ext x; by_cases hx : x ∈ s
    · have hxU : g x ∈ V ↔ x ∈ U := ⟨fun h ↦ ((Set.ext_iff.mp hU_eq x).mp ⟨h, hx⟩).1,
        fun h ↦ ((Set.ext_iff.mp hU_eq x).mpr ⟨h, hx⟩).1⟩
      simp [hx, hxU]
    · simp [hx]
  rw [hpre]
  exact (hU_open.measurableSet.inter hs.measurableSet).union
    (hs.measurableSet.compl.inter (measurable_const hV.measurableSet))

private lemma local_expected_sub_unroll_le {σ : Fin T → ℝ}
    (hX : ∀ x, x ∈ X ↔ x ∈ S ∧ f x ≤ v) (hSD : ∀ x ∈ X, ∀ y, ‖y - x‖ ≤ D → y ∈ S)
    (hv : 0 < v) (hmin : ∀ x ∈ S, f x_star ≤ f x)
    (hsmooth : IsLocallySmoothOn d L D X f grad) (hPL : SatisfiesPL d μ (f x_star) X f grad)
    (hbdd : HasBoundedGradOn d G X grad) (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedNoise d T μP noise Δ)
    (hη0 : 0 < η) (hη_ub : η < min (D / G) (1 / (4 * L))) (hμη : μ * η ≤ 1)
    (hσ_pos : ∀ t : Fin T, 0 < σ t) (hσ_lb : ∀ t : Fin T, localPowerLowerBound G Δ η D μ v ≤ σ t)
    (hx₀ : x₀ ∈ X) (hinit : f x_star + max (f x₀ - f x_star) (v / 4) ≤ v) :
    ∫ ω, (f (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) T) - f x_star) ∂μP ≤
      (1 - μ * η) ^ T * (f x₀ - f x_star) + (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 *
        ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / (σ t) ^ 2 := by
  have := hnoise.isProbabilityMeasure
  have hX_closed : IsClosed X := hsmooth.isClosed_of_mem_iff hX hSD
  let gradX := X.indicator grad; let fX := X.indicator f
  have hmeas_gradX :=
    measurable_indicator_of_isClosed_of_continuousOn hX_closed hsmooth.continuousOn_grad
  have hmeas_fX :=
    measurable_indicator_of_isClosed_of_continuousOn hX_closed hsmooth.continuousOn_obj
  have hfX_bound : ∀ x, |fX x| ≤ max |f x_star| |v| := fun x ↦ by
    classical
    by_cases hx : x ∈ X
    · rw [show fX x = f x from Set.indicator_of_mem hx f]
      have hxS := (hX x).mp hx; have hlow := hmin x hxS.1
      exact abs_le.mpr ⟨by linarith [neg_abs_le (f x_star), le_max_left |f x_star| |v|],
        by linarith [le_abs_self v, le_max_right |f x_star| |v|]⟩
    · rw [show fX x = 0 from Set.indicator_of_notMem hx f, abs_zero]; positivity
  have hgradX_bound : ∀ x, ‖gradX x‖ ≤ G := fun x ↦ by
    classical
    by_cases hx : x ∈ X
    · rw [show gradX x = grad x from Set.indicator_of_mem hx grad]; exact hbdd.2 x hx
    · rw [show gradX x = 0 from Set.indicator_of_notMem hx grad, norm_zero]; exact hbdd.1.le
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ pagdFinIter d T gradX η G σ x₀ (fun s ↦ noise s ω) k
  have hY_aem : ∀ k, AEMeasurable (Y k) μP :=
    fun k ↦ aemeasurable_pagdFinIter hmeas_gradX η G σ x₀ hnoise.aemeasurable k
  have hint_Z : ∀ k, Integrable (fun ω ↦ fX (Y k ω) - f x_star) μP := fun k ↦
    (Integrable.of_bound (hmeas_fX.comp_aemeasurable (hY_aem k)).aestronglyMeasurable
      (max |f x_star| |v|)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hfX_bound (Y k ω))).sub
      (integrable_const _)
  have hae_good : ∀ᵐ ω ∂μP,
      (∀ t ≤ T, pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t ∈ X) ∧
      (∀ t ≤ T, Y t ω = pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t) ∧
      ∀ t < T, ‖pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t + 1) -
        pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t‖ ≤ D := by
    filter_upwards [hbdd_noise.ae_forall_lt] with ω hω
    have hpath := local_pagd_pathwise_mem hX hSD hv hsmooth hPL hbdd hbdd_noise.1 hη0 hη_ub hμη
      hσ_pos hσ_lb hx₀ hinit hω
    exact ⟨hpath.1, pagdFinIter_indicator_eq_of_forall_mem hpath.1, hpath.2⟩
  have hL := hsmooth.1
  have hLη : L * η ≤ 1 := by
    have h4 : 4 * L * η < 1 :=
      (lt_div_iff₀' (by positivity : 0 < 4 * L)).mp (lt_of_lt_of_le hη_ub (min_le_right _ _))
    linarith [mul_pos hL hη0]
  have hstep_rec : ∀ (k : ℕ) (hk : k < T),
      ∫ ω, (fX (Y (k + 1) ω) - f x_star) ∂μP ≤ (1 - μ * η) * ∫ ω, (fX (Y k ω) - f x_star) ∂μP +
        (L * G ^ 2 * η ^ 2 / 2) * (σ_N ^ 2 / (σ ⟨k, hk⟩) ^ 2) := by
    intro k hk
    let U : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ gradX (Y k ω)
    let N : Ω → EuclideanSpace ℝ (Fin d) := noise k; let c : ℝ := G / σ ⟨k, hk⟩
    have hLp_U : MemLp U 2 μP :=
      MemLp.of_bound (hmeas_gradX.comp_aemeasurable (hY_aem k)).aestronglyMeasurable G
        (Eventually.of_forall fun ω ↦ hgradX_bound (Y k ω))
    have hint_Usq := (memLp_two_iff_integrable_sq_norm hLp_U.aestronglyMeasurable).mp hLp_U
    have hindep_UN : U ⟂ᵢ[μP] N :=
      (indepFun_pagdFinIter_noise hmeas_gradX η G σ x₀ hnoise.2.1 hnoise.aemeasurable k).comp
        hmeas_gradX measurable_id
    have hint_U := hLp_U.integrable one_le_two; have hint_N := hnoise.integrable k
    have hint_inner := hindep_UN.integrable_bilin hint_U hint_N (innerSL ℝ)
    have hmean_inner :=
      integral_inner_eq_zero_of_indepFun hindep_UN hint_U hint_N (hnoise.2.2.2.1 k)
    let t1 : Ω → ℝ := fun ω ↦ fX (Y k ω) - f x_star
    let t2 : Ω → ℝ := fun ω ↦ -(η * (1 - L * η / 2) * ‖U ω‖ ^ 2)
    let t3 : Ω → ℝ := fun ω ↦ (-η * c + L * η ^ 2 * c) * ⟪U ω, N ω⟫
    let t4 : Ω → ℝ := fun ω ↦ (L * η ^ 2 * c ^ 2 / 2) * ‖N ω‖ ^ 2
    have ht1 : Integrable t1 μP := hint_Z k
    have ht2 : Integrable t2 μP := (hint_Usq.const_mul (η * (1 - L * η / 2))).neg
    have ht3 : Integrable t3 μP := hint_inner.const_mul (-η * c + L * η ^ 2 * c)
    have ht4 : Integrable t4 μP := (hnoise.integrable_norm_sq k).const_mul (L * η ^ 2 * c ^ 2 / 2)
    have hae_desc : ∀ᵐ ω ∂μP, fX (Y (k + 1) ω) - f x_star ≤ (t1 ω + t2 ω) + (t3 ω + t4 ω) := by
      filter_upwards [hae_good] with ω ⟨hmem, heqY, hdist⟩
      have hYk_mem : Y k ω ∈ X := (heqY k hk.le).symm ▸ hmem k hk.le
      have hYnext_mem : Y (k + 1) ω ∈ X := (heqY (k + 1) hk).symm ▸ hmem (k + 1) hk
      have hfYnext : fX (Y (k + 1) ω) = f (Y (k + 1) ω) := Set.indicator_of_mem hYnext_mem f
      have hfYk : fX (Y k ω) = f (Y k ω) := Set.indicator_of_mem hYk_mem f
      have hU_eq : U ω = grad (Y k ω) := Set.indicator_of_mem hYk_mem grad
      have hstep : Y (k + 1) ω = Y k ω - η • (U ω + c • N ω) := by
        dsimp only [Y, U, N, c]; rw [pagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ hk,
          pagdStep_eq gradX η hbdd.1.ne' (hσ_pos ⟨k, hk⟩).ne']
      have hd_le : ‖Y (k + 1) ω - Y k ω‖ ≤ D := by
        rw [heqY (k + 1) hk, heqY k hk.le]; exact hdist k hk
      have hdesc := hsmooth.descent_le hYk_mem hd_le
      rw [← hU_eq, show Y (k + 1) ω - Y k ω = -(η • (U ω + c • N ω)) by rw [hstep]; abel,
        inner_neg_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg hη0.le, mul_pow,
        norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (div_pos hbdd.1 (hσ_pos ⟨k, hk⟩)).le, mul_pow] at hdesc
      dsimp only [t1, t2, t3, t4]; rw [hfYnext, hfYk]; linarith
    have h12 : Integrable (fun ω ↦ t1 ω + t2 ω) μP := ht1.add ht2
    have h34 : Integrable (fun ω ↦ t3 ω + t4 ω) μP := ht3.add ht4
    have h1234 : Integrable (fun ω ↦ (t1 ω + t2 ω) + (t3 ω + t4 ω)) μP := h12.add h34
    have hint_ineq := integral_mono_ae (hint_Z (k + 1)) h1234 hae_desc
    rw [integral_add h12 h34, integral_add ht1 ht2, integral_add ht3 ht4,
      show ∫ ω, t2 ω ∂μP = -(η * (1 - L * η / 2) * ∫ ω, ‖U ω‖ ^ 2 ∂μP) by
        dsimp only [t2]; rw [integral_neg, integral_const_mul],
      show ∫ ω, t3 ω ∂μP = 0 by dsimp only [t3]; rw [integral_const_mul, hmean_inner, mul_zero],
      show ∫ ω, t4 ω ∂μP = (L * G ^ 2 * η ^ 2 / 2) * (σ_N ^ 2 / (σ ⟨k, hk⟩) ^ 2) by
        dsimp only [t4, c]; rw [integral_const_mul, hnoise.2.2.2.2 k]; ring] at hint_ineq
    have hpl_ae : ∀ᵐ ω ∂μP, 2 * μ * t1 ω ≤ ‖U ω‖ ^ 2 := by
      filter_upwards [hae_good] with ω ⟨hmem, heqY, _⟩
      have hYk_mem : Y k ω ∈ X := (heqY k hk.le).symm ▸ hmem k hk.le
      change 2 * μ * (X.indicator f (Y k ω) - f x_star) ≤ ‖X.indicator grad (Y k ω)‖ ^ 2
      rw [Set.indicator_of_mem hYk_mem f, Set.indicator_of_mem hYk_mem grad]
      exact hPL.two_mul_sub_le_norm_sq hYk_mem
    have hpl_int : 2 * μ * ∫ ω, t1 ω ∂μP ≤ ∫ ω, ‖U ω‖ ^ 2 ∂μP := by
      rw [← integral_const_mul]; exact integral_mono_ae (ht1.const_mul _) hint_Usq hpl_ae
    have hUsq_nn : 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂μP := integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop : μ * η * ∫ ω, t1 ω ∂μP ≤ η * (1 - L * η / 2) * ∫ ω, ‖U ω‖ ^ 2 ∂μP :=
      (show μ * η * ∫ ω, t1 ω ∂μP = (η / 2) * (2 * μ * ∫ ω, t1 ω ∂μP) by ring).trans_le
        ((mul_le_mul_of_nonneg_left hpl_int (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by nlinarith) hUsq_nn))
    linarith
  let b : ℕ → ℝ := fun j ↦ 1 / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2
  have hunroll : ∀ k ≤ T, ∫ ω, (fX (Y k ω) - f x_star) ∂μP ≤
      (1 - μ * η) ^ k * (f x₀ - f x_star) + (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 *
        ∑ j ∈ Finset.range k, (1 - μ * η) ^ (k - 1 - j) * b j := by
    intro k hk; induction k with
    | zero => have hfX0 : fX x₀ = f x₀ := Set.indicator_of_mem hx₀ f; simp [Y, hfX0]
    | succ k ih =>
        have hk_lt : k < T := Nat.lt_of_succ_le hk
        have hstep := hstep_rec k hk_lt
        have hmul := mul_le_mul_of_nonneg_left (ih hk_lt.le) (sub_nonneg.mpr hμη)
        have hbk : b k = 1 / (σ ⟨k, hk_lt⟩) ^ 2 := by simp [b, hk_lt]
        simp only [Nat.add_sub_cancel]
        rw [geom_weighted_sum_succ (1 - μ * η) b k, hbk, pow_succ']
        have hring : (1 - μ * η) * ((1 - μ * η) ^ k * (f x₀ - f x_star) +
            (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 * ∑ j ∈ Finset.range k,
              (1 - μ * η) ^ (k - 1 - j) * b j) +
            (L * G ^ 2 * η ^ 2 / 2) * (σ_N ^ 2 / (σ ⟨k, hk_lt⟩) ^ 2) =
          (1 - μ * η) * (1 - μ * η) ^ k * (f x₀ - f x_star) +
            (L * G ^ 2 * η ^ 2 / 2) * σ_N ^ 2 * ((1 - μ * η) * ∑ j ∈ Finset.range k,
              (1 - μ * η) ^ (k - 1 - j) * b j + 1 / (σ ⟨k, hk_lt⟩) ^ 2) := by ring
        linarith
  have hT := hunroll T le_rfl
  have hae_eqT :
      (fun ω ↦ f (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) T) - f x_star) =ᵐ[μP]
        (fun ω ↦ fX (Y T ω) - f x_star) := by
    filter_upwards [hae_good] with ω ⟨hmem, heqY, _⟩
    change f _ - f x_star = X.indicator f (Y T ω) - f x_star
    rw [heqY T le_rfl, Set.indicator_of_mem (hmem T le_rfl) f]
  rw [integral_congr_ae hae_eqT]
  have hsum_eq : ∑ j ∈ Finset.range T, (1 - μ * η) ^ (T - 1 - j) * b j =
      ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / (σ t) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [b, t.isLt, ↓reduceDIte, pow_mul, contrFactor_sq hμη, mul_one_div]
  rwa [hsum_eq] at hT

private lemma ctg_noise_sum_nonneg [NeZero T] {σ_lb : ℝ} (hfeas_P : σ_lb ^ 2 ≤ Pavg) :
    let tsw := ctgSwitchIdx T Pavg μ η σ_lb
    0 ≤ (∑ t ∈ Finset.Iio tsw, (contrFactor μ η) ^ (2 * (T - (t : ℕ) - 1))) / σ_lb ^ 2 +
      (∑ t ∈ Finset.Ici tsw, (contrFactor μ η) ^ (T - (t : ℕ) - 1)) ^ 2 /
        ((T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2) := by
  intro tsw
  have htsw_lt : (tsw : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr tsw.isLt.le
  have hres_nn : 0 ≤ (T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right htsw_lt (sq_nonneg σ_lb),
      mul_le_mul_of_nonneg_left hfeas_P (Nat.cast_nonneg T)]
  exact add_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (contrFactor_nonneg μ η) _) (sq_nonneg _))
    (div_nonneg (sq_nonneg _) hres_nn)

/-- Domain-relativized local `PAGD` convergence theorem under `CtG` power allocation: whenever
`X = {x ∈ S | f x ≤ v}` has closed `D`-neighborhood inside `S` (`S = univ` for unconstrained
optimization or the open set of Schur-stable gains for LQR), `f` is locally $(L, D)$-smooth,
$\mu$-PL, and $G$-gradient-bounded on `X`, $\mu\eta < 1$, and $f(x^\star) + \max(f(x_0) -
f(x^\star), v / 4) \le v$, the `CtG` iterates remain in `X` almost surely for all $t \le T$ and
satisfy the sharp expected last-iterate suboptimality bound. -/
theorem local_pagd_on_domain [NeZero T]
    (hX : ∀ x, x ∈ X ↔ x ∈ S ∧ f x ≤ v) (hSD : ∀ x ∈ X, ∀ y, ‖y - x‖ ≤ D → y ∈ S)
    (hv : 0 < v) (hmin : ∀ x ∈ S, f x_star ≤ f x)
    (hsmooth : IsLocallySmoothOn d L D X f grad) (hPL : SatisfiesPL d μ (f x_star) X f grad)
    (hbdd : HasBoundedGradOn d G X grad) (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedNoise d T μP noise Δ)
    (hη0 : 0 < η) (hη_ub : η < min (D / G) (1 / (4 * L)))
    (hμη : μ * η < 1) (hP : 0 < Pavg) (hbudget : localPowerLowerBoundSq G Δ η D μ v ≤ Pavg)
    (hx₀ : x₀ ∈ X) (hinit : f x_star + max (f x₀ - f x_star) (v / 4) ≤ v) :
    let σ_lb := localPowerLowerBound G Δ η D μ v; let σ := ctgPower T Pavg μ η σ_lb
    let tsw := ctgSwitchIdx T Pavg μ η σ_lb; let γ := contrFactor μ η
    (∀ᵐ ω ∂μP, ∀ t ≤ T, pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t ∈ X) ∧
      ∫ ω, (f (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) T) - f x_star) ∂μP ≤
        (1 - μ * η) ^ T * (f x₀ - f x_star) + L * G ^ 2 * η ^ 2 * σ_N ^ 2 *
          ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (T - (t : ℕ) - 1))) / σ_lb ^ 2 +
            (∑ t ∈ Finset.Ici tsw, γ ^ (T - (t : ℕ) - 1)) ^ 2 /
              ((T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2)) := by
  intro σ_lb σ tsw γ
  have hγ0 : 0 < γ := contrFactor_pos hμη; have hγ1 : γ ≤ 1 := (contrFactor_lt_one hPL.1 hη0).le
  have hfeas_P : σ_lb ^ 2 ≤ Pavg := by rwa [sq_localPowerLowerBound]
  have hσ_pos := ctgPower_pos (T := T) hγ0 hP hfeas_P
  have hσ_lb := le_ctgPower (T := T) hγ0 hγ1 hP hfeas_P
  have hae_mem : ∀ᵐ ω ∂μP, ∀ t ≤ T, pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t ∈ X := by
    filter_upwards [hbdd_noise.ae_forall_lt] with ω hω
    exact (local_pagd_pathwise_mem hX hSD hv hsmooth hPL hbdd hbdd_noise.1 hη0 hη_ub hμη.le
      hσ_pos hσ_lb hx₀ hinit hω).1
  have hunroll := local_expected_sub_unroll_le hX hSD hv hmin hsmooth hPL hbdd hnoise hbdd_noise
    hη0 hη_ub hμη.le hσ_pos hσ_lb hx₀ hinit
  have hctg_sum := sum_div_sq_ctgPower (T := T) hγ0 hP hfeas_P
  dsimp only [σ, tsw, γ] at hunroll hctg_sum ⊢
  rw [hctg_sum] at hunroll; simp_rw [Nat.sub_right_comm T 1] at hunroll
  have hS_nn := ctg_noise_sum_nonneg (T := T) (μ := μ) (η := η) hfeas_P
  dsimp only at hS_nn; have hL := hsmooth.1
  refine ⟨hae_mem, hunroll.trans ?_⟩
  nlinarith [mul_nonneg (by positivity : 0 ≤ L * G ^ 2 * η ^ 2 * σ_N ^ 2) hS_nn]

/-- Average expected transmitted-signal power bound $\frac{1}{T}\sum_{t=0}^{T-1}
\mathbb{E}[\|\mathrm{enc}(\nabla f(x_t))\|^2] \le \bar{\sigma}_p^2$ on a localized domain `X`
without assuming global Borel measurability of `grad` outside `X`. -/
theorem local_pagd_on_domain_avg_encode_power_le [NeZero T]
    (hX : ∀ x, x ∈ X ↔ x ∈ S ∧ f x ≤ v) (hSD : ∀ x ∈ X, ∀ y, ‖y - x‖ ≤ D → y ∈ S)
    (hv : 0 < v) (hsmooth : IsLocallySmoothOn d L D X f grad)
    (hPL : SatisfiesPL d μ (f x_star) X f grad) (hbdd : HasBoundedGradOn d G X grad)
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedNoise d T μP noise Δ)
    (hη0 : 0 < η) (hη_ub : η < min (D / G) (1 / (4 * L)))
    (hμη : μ * η < 1) (hP : 0 < Pavg) (hbudget : localPowerLowerBoundSq G Δ η D μ v ≤ Pavg)
    (hx₀ : x₀ ∈ X) (hinit : f x_star + max (f x₀ - f x_star) (v / 4) ≤ v) :
    let σ_lb := localPowerLowerBound G Δ η D μ v; let σ := ctgPower T Pavg μ η σ_lb
    (∑ t : Fin T, ∫ ω, ‖pagdEncode d (σ t) G
      (grad (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2 ∂μP) /
        (T : ℝ) ≤ Pavg := by
  intro σ_lb σ; have := hnoise.isProbabilityMeasure
  let gradX := X.indicator grad
  have hmeas_gradX : Measurable gradX := measurable_indicator_of_isClosed_of_continuousOn
    (hsmooth.isClosed_of_mem_iff hX hSD) hsmooth.continuousOn_grad
  have hγ0 : 0 < contrFactor μ η := contrFactor_pos hμη
  have hγ1 : contrFactor μ η ≤ 1 := (contrFactor_lt_one hPL.1 hη0).le
  have hfeas_P : σ_lb ^ 2 ≤ Pavg := by rwa [sq_localPowerLowerBound]
  have htraj_X : ∀ t : Fin T, ∀ᵐ ω ∂μP,
      ‖gradX (pagdFinIter d T gradX η G σ x₀ (fun s ↦ noise s ω) (t : ℕ))‖ ≤ G := fun t ↦
    Eventually.of_forall fun ω ↦ by
      classical
      by_cases hx : pagdFinIter d T gradX η G σ x₀ (fun s ↦ noise s ω) (t : ℕ) ∈ X
      · rw [show gradX _ = grad _ from Set.indicator_of_mem hx grad]; exact hbdd.2 _ hx
      · rw [show gradX _ = 0 from Set.indicator_of_notMem hx grad, norm_zero]; exact hbdd.1.le
  have hpwrX := avg_expected_encode_power_le hmeas_gradX x₀ hnoise.aemeasurable hbdd.1
    (ctgPower_satisfiesAvgPower hγ0 hP hfeas_P) htraj_X
  have hcongr_sum : ∑ t : Fin T, ∫ ω, ‖pagdEncode d (σ t) G
      (grad (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2 ∂μP =
    ∑ t : Fin T, ∫ ω, ‖pagdEncode d (σ t) G
      (gradX (pagdFinIter d T gradX η G σ x₀ (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2 ∂μP :=
    Finset.sum_congr rfl fun t _ ↦ integral_congr_ae (by
      filter_upwards [hbdd_noise.ae_forall_lt] with ω hω
      have hmem := (local_pagd_pathwise_mem hX hSD hv hsmooth hPL hbdd hbdd_noise.1 hη0 hη_ub
        hμη.le (ctgPower_pos hγ0 hP hfeas_P) (le_ctgPower hγ0 hγ1 hP hfeas_P) hx₀ hinit hω).1
      have heq := pagdFinIter_indicator_eq_of_forall_mem hmem (t : ℕ) t.isLt.le
      change ‖pagdEncode d (σ t) G (grad _)‖ ^ 2 =
        ‖pagdEncode d (σ t) G (X.indicator grad (pagdFinIter d T (X.indicator grad) η G σ x₀
          (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2
      rw [heq, Set.indicator_of_mem (hmem (t : ℕ) t.isLt.le) grad])
  rwa [hcongr_sum]
end LocalConvergence

/-! ### Locally Constrained PAGD Convergence on Euclidean Space -/

section TheoremLocalPAGD
variable {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
  {L D μ v G Δ η Pavg σ_N : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x_star x₀ : EuclideanSpace ℝ (Fin d)} {noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma forall_eq_of_forall_mem_sublevelSet_eq
    (hv : f x_star < v) (hmin : IsMinOn f univ x_star)
    (hsmooth : IsLocallySmoothOn d L D (sublevelSet d f v) f grad)
    (hconst_X : ∀ x ∈ sublevelSet d f v, f x = f x_star) (z : EuclideanSpace ℝ (Fin d)) :
    f z = f x_star := by
  by_contra hz_ne
  obtain ⟨_, _, w, hwX, _, _, hw_ne⟩ := exists_min_and_near_sublevel_of_ne hv hmin hsmooth hz_ne
  exact hw_ne (hconst_X w hwX)

private lemma mul_lt_one_of_pl_le (hL : 0 < L) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hη_ub : η < min (D / G) (1 / (4 * L))) : μ * η < 1 := by
  have h1 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hη_ub (min_le_right _ _)) hL
  have h2 : L * (1 / (4 * L)) = 1 / 4 := by have := hL.ne'; field_simp
  nlinarith [mul_le_mul_of_nonneg_right hμL hη0.le]

private lemma init_bound_of_le_half (hv : 0 < v) (hmin : IsMinOn f univ x_star)
    (hfstar : 0 ≤ f x_star) (hx₀ : f x₀ ≤ v / 2) :
    f x_star + max (f x₀ - f x_star) (v / 4) ≤ v := by
  have hfstar_le : f x_star ≤ v / 2 := (isMinOn_iff.mp hmin x₀ (mem_univ x₀)).trans hx₀
  have hgap_le : f x₀ - f x_star ≤ v / 2 := (sub_le_self (f x₀) hfstar).trans hx₀
  rcases le_total (f x₀ - f x_star) (v / 4) with hle | hle
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left hle]
    calc f x_star + (f x₀ - f x_star) ≤ v / 2 + v / 2 := add_le_add hfstar_le hgap_le
      _ = v := add_halves v

/-- Locally constrained `PAGD` convergence under `CtG` power allocation on $\mathbb{R}^d$: for
$f : \mathbb{R}^d \to \mathbb{R}_{\ge 0}$, $v > 0$, $\mathcal{X} = \{x : f(x) \le v\}$, step-size
$0 < \eta < \min(D / G, 1 / (4L))$, feasible budget $\sigma_{\mathrm{lb}}^2 \le \bar{\sigma}_p^2$
with $\bar{\sigma}_p^2 > 0$, and initialization $f(x_0) \le v / 2$, all iterates $x_t$ ($t \le T$)
remain in $\mathcal{X}$ almost surely and the expected final suboptimality satisfies the sharp
`CtG` water-filling bound (with the square exponent restored on the geometric-phase sum). -/
theorem thm_local_pagd [NeZero T] (hv : 0 < v) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hmin : IsMinOn f univ x_star) (hsmooth : IsLocallySmoothOn d L D (sublevelSet d f v) f grad)
    (hPL : SatisfiesPL d μ (f x_star) (sublevelSet d f v) f grad)
    (hbdd : HasBoundedGradOn d G (sublevelSet d f v) grad)
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedNoise d T μP noise Δ)
    (hη0 : 0 < η) (hη_ub : η < min (D / G) (1 / (4 * L)))
    (hP : 0 < Pavg) (hbudget : localPowerLowerBoundSq G Δ η D μ v ≤ Pavg) (hx₀ : f x₀ ≤ v / 2) :
    let σ_lb := localPowerLowerBound G Δ η D μ v; let σ := ctgPower T Pavg μ η σ_lb
    let tsw := ctgSwitchIdx T Pavg μ η σ_lb; let γ := contrFactor μ η
    (∀ᵐ ω ∂μP, ∀ t ≤ T,
        pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t ∈ sublevelSet d f v) ∧
      ∫ ω, (f (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) T) - f x_star) ∂μP ≤
        (1 - μ * η) ^ T * (f x₀ - f x_star) + L * G ^ 2 * η ^ 2 * σ_N ^ 2 *
          ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (T - (t : ℕ) - 1))) / σ_lb ^ 2 +
            (∑ t ∈ Finset.Ici tsw, γ ^ (T - (t : ℕ) - 1)) ^ 2 /
              ((T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2)) := by
  intro σ_lb σ tsw γ
  have hfx_star_lt_v : f x_star < v :=
    (isMinOn_iff.mp hmin x₀ (mem_univ x₀)).trans_lt (hx₀.trans_lt (by linarith))
  have hinit := init_bound_of_le_half hv hmin (hf_nonneg x_star) hx₀
  by_cases hne : ∃ w ∈ sublevelSet d f v, f w ≠ f x_star
  · have hμL := pl_le_localSmooth_of_exists_ne hfx_star_lt_v hmin hsmooth hPL hne
    exact local_pagd_on_domain (S := univ) (fun x ↦ by simp) (fun _ _ _ _ ↦ mem_univ _) hv
      (fun x hx ↦ isMinOn_iff.mp hmin x hx) hsmooth hPL hbdd hnoise hbdd_noise hη0 hη_ub
      (mul_lt_one_of_pl_le hsmooth.1 hμL hη0 hη_ub) hP hbudget
      (mem_sublevelSet_iff.mpr (by linarith)) hinit
  · push Not at hne
    have hconst := forall_eq_of_forall_mem_sublevelSet_eq hfx_star_lt_v hmin hsmooth hne
    refine ⟨Eventually.of_forall fun ω t _ ↦ mem_sublevelSet_iff.mpr (hconst _ ▸ hfx_star_lt_v.le),
      ?_⟩
    simp only [hconst, sub_self, integral_zero, mul_zero, zero_add]
    have hfeas_P : σ_lb ^ 2 ≤ Pavg := by dsimp only [σ_lb]; rwa [sq_localPowerLowerBound]
    have hL := hsmooth.1; exact mul_nonneg (by positivity) (ctg_noise_sum_nonneg hfeas_P)

/-- Literal probability-one sublevel invariance $\mu_P(\{\omega : x_t(\omega) \in \mathcal{X}\}) =
1$ for every $t \le T$ under the assumptions of `thm_local_pagd`. -/
theorem thm_local_pagd_prob_mem_sublevelSet_eq_one [NeZero T] (hv : 0 < v)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hmin : IsMinOn f univ x_star)
    (hsmooth : IsLocallySmoothOn d L D (sublevelSet d f v) f grad)
    (hPL : SatisfiesPL d μ (f x_star) (sublevelSet d f v) f grad)
    (hbdd : HasBoundedGradOn d G (sublevelSet d f v) grad)
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedNoise d T μP noise Δ)
    (hη0 : 0 < η) (hη_ub : η < min (D / G) (1 / (4 * L)))
    (hP : 0 < Pavg) (hbudget : localPowerLowerBoundSq G Δ η D μ v ≤ Pavg) (hx₀ : f x₀ ≤ v / 2) :
    let σ_lb := localPowerLowerBound G Δ η D μ v; let σ := ctgPower T Pavg μ η σ_lb
    ∀ t ≤ T, μP {ω | pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) t ∈ sublevelSet d f v} =
      1 := by
  intro σ_lb σ t ht; have := hnoise.isProbabilityMeasure
  have hae := (thm_local_pagd hv hf_nonneg hmin hsmooth hPL hbdd hnoise hbdd_noise hη0 hη_ub hP
    hbudget hx₀).1
  exact prob_eq_one_of_ae (by filter_upwards [hae] with ω hω using hω t ht)

/-- Average expected transmitted-signal power $\frac{1}{T}\sum_{t=0}^{T-1}
\mathbb{E}[\|\mathrm{enc}(\nabla f(x_t))\|^2] \le \bar{\sigma}_p^2$ under `thm_local_pagd`. -/
theorem thm_local_pagd_avg_encode_power_le [NeZero T] (hv : 0 < v) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hmin : IsMinOn f univ x_star) (hsmooth : IsLocallySmoothOn d L D (sublevelSet d f v) f grad)
    (hPL : SatisfiesPL d μ (f x_star) (sublevelSet d f v) f grad)
    (hbdd : HasBoundedGradOn d G (sublevelSet d f v) grad)
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedNoise d T μP noise Δ)
    (hη0 : 0 < η) (hη_ub : η < min (D / G) (1 / (4 * L)))
    (hP : 0 < Pavg) (hbudget : localPowerLowerBoundSq G Δ η D μ v ≤ Pavg) (hx₀ : f x₀ ≤ v / 2) :
    let σ_lb := localPowerLowerBound G Δ η D μ v; let σ := ctgPower T Pavg μ η σ_lb
    (∑ t : Fin T, ∫ ω, ‖pagdEncode d (σ t) G
      (grad (pagdFinIter d T grad η G σ x₀ (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2 ∂μP) /
        (T : ℝ) ≤ Pavg := by
  intro σ_lb σ
  have hfx_star_lt_v : f x_star < v :=
    (isMinOn_iff.mp hmin x₀ (mem_univ x₀)).trans_lt (hx₀.trans_lt (by linarith))
  have hinit := init_bound_of_le_half hv hmin (hf_nonneg x_star) hx₀
  by_cases hne : ∃ w ∈ sublevelSet d f v, f w ≠ f x_star
  · have hμL := pl_le_localSmooth_of_exists_ne hfx_star_lt_v hmin hsmooth hPL hne
    exact local_pagd_on_domain_avg_encode_power_le (S := univ) (fun x ↦ by simp)
      (fun _ _ _ _ ↦ mem_univ _) hv hsmooth hPL hbdd hnoise hbdd_noise hη0 hη_ub
      (mul_lt_one_of_pl_le hsmooth.1 hμL hη0 hη_ub) hP hbudget
      (mem_sublevelSet_iff.mpr (by linarith)) hinit
  · push Not at hne
    have hconst := forall_eq_of_forall_mem_sublevelSet_eq hfx_star_lt_v hmin hsmooth hne
    have hgrad0 : ∀ z, grad z = 0 := fun z ↦
      grad_eq_zero_of_hasFDerivAt_of_isMinOn_univ
        (hsmooth.hasFDerivAt_of_mem (mem_sublevelSet_iff.mpr (hconst z ▸ hfx_star_lt_v.le)))
        (isMinOn_iff.mpr fun y _ ↦ by rw [hconst y, hconst z])
    simp only [hgrad0, pagdEncode_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, Finset.sum_const_zero, zero_div]
    exact hP.le
end TheoremLocalPAGD

/-! ### Verified Counterexample to the Unsquared Geometric-Tail Formula -/

private lemma quadObj_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    quadObj d x = (1 / 2) * ‖x‖ ^ 2 := rfl
private lemma quadGrad_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : quadGrad d x = x := rfl

private lemma quadGrad_pagdFinIter_norm_sq_integral {d T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {η G σ_N : ℝ} {σ : Fin T → ℝ} {noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hG : 0 < G) (hσ : ∀ t : Fin T, 0 < σ t)
    (hnoise : IsZeroMeanBoundedVarNoise d μP noise σ_N) :
    ∫ ω, ‖pagdFinIter d T (quadGrad d) η G σ 0 (fun s ↦ noise s ω) T‖ ^ 2 ∂μP =
      ∑ t : Fin T, (1 - η) ^ (2 * (T - 1 - (t : ℕ))) * ((G * η) ^ 2 * σ_N ^ 2 / (σ t) ^ 2) := by
  have := hnoise.isProbabilityMeasure
  have hmeas_qg : Measurable (quadGrad d) := (isSmoothObjective_quadObj d).measurable_grad
  let X_iter : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ pagdFinIter d T (quadGrad d) η G σ 0 (fun s ↦ noise s ω) k
  have hLp : ∀ k ≤ T, MemLp (X_iter k) 2 μP := by
    intro k hk; induction k with
    | zero => exact memLp_const 0
    | succ k ih =>
        have hk_lt : k < T := Nat.lt_of_succ_le hk
        have hstep_eq : X_iter (k + 1) = fun ω ↦
            (1 - η) • X_iter k ω - (G * η / σ ⟨k, hk_lt⟩) • noise k ω := by
          ext ω i; dsimp only [X_iter]
          rw [pagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ hk_lt,
            pagdStep_eq (quadGrad d) η hG.ne' (hσ ⟨k, hk_lt⟩).ne', quadGrad_apply]
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hstep_eq]; exact ((ih hk_lt.le).const_smul (1 - η)).sub
          ((hnoise.2.2.1 k).const_smul (G * η / σ ⟨k, hk_lt⟩))
  let b : ℕ → ℝ := fun j ↦ (G * η) ^ 2 * σ_N ^ 2 / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2
  have hunroll : ∀ k ≤ T, ∫ ω, ‖X_iter k ω‖ ^ 2 ∂μP =
      ∑ j ∈ Finset.range k, ((1 - η) ^ 2) ^ (k - 1 - j) * b j := by
    intro k hk; induction k with
    | zero => simp [X_iter]
    | succ k ih =>
        have hk_lt : k < T := Nat.lt_of_succ_le hk; let c : ℝ := G * η / σ ⟨k, hk_lt⟩
        have hstep_pt : ∀ ω, ‖X_iter (k + 1) ω‖ ^ 2 =
            (1 - η) ^ 2 * ‖X_iter k ω‖ ^ 2 - 2 * (1 - η) * c * ⟪X_iter k ω, noise k ω⟫ +
              c ^ 2 * ‖noise k ω‖ ^ 2 := fun ω ↦ by
          have hv : X_iter (k + 1) ω = (1 - η) • X_iter k ω - c • noise k ω := by
            ext i; dsimp only [X_iter, c]; rw [pagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ hk_lt,
              pagdStep_eq (quadGrad d) η hG.ne' (hσ ⟨k, hk_lt⟩).ne', quadGrad_apply]
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hv, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
        have hLp_k := hLp k hk_lt.le
        have hint_Xsq := (memLp_two_iff_integrable_sq_norm hLp_k.aestronglyMeasurable).mp hLp_k
        have hindep := indepFun_pagdFinIter_noise hmeas_qg η G σ 0 hnoise.2.1 hnoise.aemeasurable k
        have hint_Xk := hLp_k.integrable one_le_two; have hint_Nk := hnoise.integrable k
        have hmean0 := integral_inner_eq_zero_of_indepFun hindep hint_Xk hint_Nk (hnoise.2.2.2.1 k)
        have ha : Integrable (fun ω ↦ (1 - η) ^ 2 * ‖X_iter k ω‖ ^ 2) μP := hint_Xsq.const_mul _
        have hb : Integrable (fun ω ↦ 2 * (1 - η) * c * ⟪X_iter k ω, noise k ω⟫) μP :=
          (hindep.integrable_bilin hint_Xk hint_Nk (innerSL ℝ)).const_mul _
        have hab : Integrable (fun ω ↦ (1 - η) ^ 2 * ‖X_iter k ω‖ ^ 2 -
            2 * (1 - η) * c * ⟪X_iter k ω, noise k ω⟫) μP := ha.sub hb
        have hc_int : Integrable (fun ω ↦ c ^ 2 * ‖noise k ω‖ ^ 2) μP :=
          (hnoise.integrable_norm_sq k).const_mul _
        rw [show (fun ω ↦ ‖X_iter (k + 1) ω‖ ^ 2) = fun ω ↦
            ((1 - η) ^ 2 * ‖X_iter k ω‖ ^ 2 - 2 * (1 - η) * c * ⟪X_iter k ω, noise k ω⟫) +
              c ^ 2 * ‖noise k ω‖ ^ 2 by ext ω; exact hstep_pt ω,
          integral_add hab hc_int, integral_sub ha hb, integral_const_mul,
          integral_const_mul, integral_const_mul, hmean0, mul_zero, sub_zero,
          hnoise.2.2.2.2 k, ih hk_lt.le]
        simp only [Nat.add_sub_cancel]; rw [geom_weighted_sum_succ ((1 - η) ^ 2) b k]
        exact congrArg _ (by simp only [b, hk_lt, ↓reduceDIte, c]; ring)
  rw [hunroll T le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [b, t.isLt, pow_mul]

/-- Concrete scalar quadratic counterexample ($d = 1$, $T = 5$, $f(x) = \frac{1}{2}\|x\|^2$,
$L = \mu = 1$, $v = 100$, $G = 20$, $D = 1000$, $\eta = 1 / 10$, $\sigma_N = \Delta = 1 / 100$,
$\bar{\sigma}_p^2 = 10$, $x_0 = 0$) satisfying every standing and local hypothesis of
`thm_local_pagd`, yet strictly violating the unsquared geometric-tail bound. -/
theorem counterexample_local_pagd_unsquared_bound :
    let f := quadObj 1; let grad := quadGrad 1
    let x_star : EuclideanSpace ℝ (Fin 1) := 0; let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let v₀ : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 / 100 : ℝ)
    let noise := rademacherNoise 1 v₀
    let L : ℝ := 1; let D : ℝ := 1000; let μ : ℝ := 1; let v : ℝ := 100
    let G : ℝ := 20; let η : ℝ := 1 / 10; let σ_N : ℝ := 1 / 100; let Δ : ℝ := 1 / 100
    let Pavg : ℝ := 10; let σ_lb := localPowerLowerBound G Δ η D μ v
    let σ := ctgPower 5 Pavg μ η σ_lb; let tsw := ctgSwitchIdx 5 Pavg μ η σ_lb
    let γ := contrFactor μ η
    0 < v ∧ (∀ x, 0 ≤ f x) ∧ IsMinOn f univ x_star ∧
      IsLocallySmoothOn 1 L D (sublevelSet 1 f v) f grad ∧
      SatisfiesPL 1 μ (f x_star) (sublevelSet 1 f v) f grad ∧
      HasBoundedGradOn 1 G (sublevelSet 1 f v) grad ∧
      IsZeroMeanBoundedVarNoise 1 rademacherMeasure noise σ_N ∧
      IsAlmostSurelyBoundedNoise 1 5 rademacherMeasure noise Δ ∧
      0 < η ∧ η < min (D / G) (1 / (4 * L)) ∧ 0 < Pavg ∧
      localPowerLowerBoundSq G Δ η D μ v ≤ Pavg ∧ f x₀ ≤ v / 2 ∧
      (1 - μ * η) ^ 5 * (f x₀ - f x_star) + L * G ^ 2 * η ^ 2 * σ_N ^ 2 *
          ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (5 - (t : ℕ) - 1))) / σ_lb ^ 2 +
            (∑ t ∈ Finset.Ici tsw, γ ^ (5 - (t : ℕ) - 1)) /
              ((5 : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2)) <
        ∫ ω, (f (pagdFinIter 1 5 grad η G σ x₀ (fun s ↦ noise s ω) 5) -
          f x_star) ∂rademacherMeasure := by
  intro f grad x_star x₀ v₀ noise L D μ v G η σ_N Δ Pavg σ_lb σ tsw γ
  have hv₀_norm : ‖v₀‖ = 1 / 100 := by simp [v₀, PiLp.norm_single]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by dsimp only [f]; rw [quadObj_apply]; positivity
  have hsmooth : IsLocallySmoothOn 1 L D (sublevelSet 1 f v) f grad :=
    (isSmoothObjective_quadObj 1).isLocallySmoothOn (by norm_num) _
  have hPL : SatisfiesPL 1 μ (f x_star) (sublevelSet 1 f v) f grad :=
    ⟨by norm_num, fun x _ ↦ (satisfiesPL_quadObj 1).2 x (mem_univ x)⟩
  have hbdd : HasBoundedGradOn 1 G (sublevelSet 1 f v) grad := by
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    rw [mem_sublevelSet_iff] at hx; dsimp only [f, grad, v, G] at hx ⊢
    rw [quadObj_apply] at hx; rw [quadGrad_apply]; nlinarith [norm_nonneg x]
  have hnoise_var : IsZeroMeanBoundedVarNoise 1 rademacherMeasure noise σ_N := by
    have h := isZeroMeanBoundedVarNoise_rademacherNoise 1 v₀; rwa [hv₀_norm] at h
  have hnoise_bdd : IsAlmostSurelyBoundedNoise 1 5 rademacherMeasure noise Δ :=
    isAlmostSurelyBoundedNoise_rademacherNoise_of_le 1 5 v₀ (by rw [hv₀_norm])
  have hlb_sq_val : localPowerLowerBoundSq G Δ η D μ v = 1 / 1250 := by
    rw [localPowerLowerBoundSq_def]; dsimp only [G, Δ, η, D, μ, v]; norm_num
  have hσ_lb_sq : σ_lb ^ 2 = 1 / 1250 := by
    dsimp only [σ_lb]; rw [sq_localPowerLowerBound, hlb_sq_val]
  have hfeas_P : σ_lb ^ 2 ≤ Pavg := by rw [hσ_lb_sq]; dsimp only [Pavg]; norm_num
  have hγ0 : 0 < γ := contrFactor_pos (by dsimp only [μ, η]; norm_num)
  have hγ1 : γ < 1 := contrFactor_lt_one (by dsimp only [μ]; norm_num) (by dsimp only [η]; norm_num)
  have hγ4 : γ ^ 4 = 81 / 100 := by
    have hγ_sq : γ ^ 2 = 9 / 10 := by
      dsimp only [γ]; rw [contrFactor_sq (by dsimp only [μ, η]; norm_num)]; norm_num [μ, η]
    calc γ ^ 4 = (γ ^ 2) ^ 2 := by ring
      _ = 81 / 100 := by rw [hγ_sq]; norm_num
  have hP_pos : 0 < Pavg := by dsimp only [Pavg]; norm_num
  have htsw : tsw = 0 := by
    dsimp only [tsw]; rw [ctgSwitchIdx_eq_iff hγ0 hγ1 hP_pos hfeas_P 0]
    refine ⟨?_, fun t ht ↦ absurd ht (Fin.not_lt_zero t)⟩
    have hgeom : (1 - γ ^ 5) / (1 - γ) = ∑ k ∈ Finset.range 5, γ ^ k := by
      rw [div_eq_iff (sub_pos.mpr hγ1).ne']; linarith [geom_sum_mul_neg γ 5]
    have hsum_le5 : ∑ k ∈ Finset.range 5, γ ^ k ≤ 5 :=
      (Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hγ0.le hγ1.le).trans_eq (by norm_num)
    simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat]
    change ((1 - γ ^ 5) / (1 - γ)) * (σ_lb ^ 2 / (5 * Pavg)) ≤ γ ^ 4
    rw [hgeom, hσ_lb_sq, hγ4]; dsimp only [Pavg]; nlinarith
  refine ⟨by norm_num [v], hf_nn, isMinOn_quadObj_zero 1, hsmooth, hPL, hbdd, hnoise_var,
    hnoise_bdd, by norm_num [η], by norm_num [η, D, G, L], hP_pos,
    by rw [hlb_sq_val]; norm_num [Pavg], by simp [f, x₀, quadObj_apply, v]; norm_num, ?_⟩
  have hf0 : f x_star = 0 := by simp [f, x_star, quadObj_apply]
  have hx0_eq : f x₀ = 0 := by simp [f, x₀, quadObj_apply]
  let S : ℝ := ∑ t : Fin 5, γ ^ (4 - (t : ℕ))
  have hS_pos : 0 < S := Finset.sum_pos (fun t _ ↦ pow_pos hγ0 _) Finset.univ_nonempty
  have hIio0 : Finset.Iio (0 : Fin 5) = ∅ := by ext t; simp
  have hIci0 : Finset.Ici (0 : Fin 5) = Finset.univ := by ext t; simp
  have hS_eq : ∑ t ∈ Finset.Ici (0 : Fin 5), γ ^ (5 - (t : ℕ) - 1) = S := by
    rw [hIci0]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [show 5 - (t : ℕ) - 1 = 4 - (t : ℕ) by omega]
  have hrhs_eq : (1 - μ * η) ^ 5 * (f x₀ - f x_star) + L * G ^ 2 * η ^ 2 * σ_N ^ 2 *
      ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (5 - (t : ℕ) - 1))) / σ_lb ^ 2 +
        (∑ t ∈ Finset.Ici tsw, γ ^ (5 - (t : ℕ) - 1)) /
          ((5 : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2)) = S / 125000 := by
    rw [htsw, hIio0, hS_eq, Finset.sum_empty, zero_div, zero_add]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, hx0_eq, hf0, L, G, η, σ_N, Pavg]
    ring
  have hσ_pos : ∀ t : Fin 5, 0 < σ t := ctgPower_pos hγ0 hP_pos hfeas_P
  have hσ_sq_le : ∀ t : Fin 5, (σ t) ^ 2 ≤ 50 / S := fun t ↦ by
    have hsq : (σ t) ^ 2 = ctgPowerSq 5 Pavg μ η σ_lb t := sq_ctgPower hγ0 hP_pos hfeas_P t
    have hge0 : ctgSwitchIdx 5 Pavg μ η σ_lb ≤ t := by
      change tsw ≤ t; rw [htsw]; exact Fin.zero_le t
    have hval := ctgPowerSq_of_le hγ0 hP_pos hfeas_P hge0; dsimp only at hval
    have hsum_denom : ∑ ℓ ∈ Finset.Ici (ctgSwitchIdx 5 Pavg μ η σ_lb),
        (contrFactor μ η) ^ (5 - 1 - (ℓ : ℕ)) = S := by
      change ∑ ℓ ∈ Finset.Ici tsw, γ ^ (4 - (ℓ : ℕ)) = S; rw [htsw, hIci0]
    have hres_eq : ((5 : ℕ) : ℝ) * Pavg - (ctgSwitchIdx 5 Pavg μ η σ_lb : ℝ) * σ_lb ^ 2 = 50 := by
      change ((5 : ℕ) : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2 = 50
      rw [htsw]; dsimp only [Pavg]; norm_num
    rw [hsq, hval, hsum_denom, hres_eq]
    have hpow_le1 : (contrFactor μ η) ^ (5 - 1 - (t : ℕ)) ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le1 hS_pos.le)
      (by norm_num)).trans_eq (by ring)
  have hlhs_eq : ∫ ω, (f (pagdFinIter 1 5 grad η G σ x₀ (fun s ↦ noise s ω) 5) -
      f x_star) ∂rademacherMeasure = (1 / 2) * ∑ t : Fin 5, (1 - η) ^ (2 * (5 - 1 - (t : ℕ))) *
        ((G * η) ^ 2 * σ_N ^ 2 / (σ t) ^ 2) := by
    rw [hf0]; simp only [sub_zero, f, quadObj_apply, integral_const_mul]
    rw [quadGrad_pagdFinIter_norm_sq_integral (by norm_num [G]) hσ_pos hnoise_var]
  rw [hrhs_eq, hlhs_eq]
  have hterm_ge : ∀ t : Fin 5, (1 - η) ^ (2 * (4 - (t : ℕ))) * (S / 125000) ≤
      (1 - η) ^ (2 * (5 - 1 - (t : ℕ))) * ((G * η) ^ 2 * σ_N ^ 2 / (σ t) ^ 2) := fun t ↦ by
    have hrec : S / 50 ≤ 1 / (σ t) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 50) (pow_pos (hσ_pos t) 2)]
      have hm := mul_le_mul_of_nonneg_left (hσ_sq_le t) hS_pos.le
      rw [mul_div_cancel₀ _ hS_pos.ne'] at hm; linarith
    have hc_val : (G * η) ^ 2 * σ_N ^ 2 = 1 / 2500 := by dsimp only [G, η, σ_N]; norm_num
    rw [show 5 - 1 - (t : ℕ) = 4 - (t : ℕ) from rfl, hc_val,
      show (1 / 2500 : ℝ) / (σ t) ^ 2 = (1 / 2500) * (1 / (σ t) ^ 2) by ring,
      show S / 125000 = (1 / 2500) * (S / 50) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrec (by norm_num))
      (pow_nonneg (by dsimp only [η]; norm_num) _)
  have hsum_ge : (∑ t : Fin 5, (1 - η) ^ (2 * (4 - (t : ℕ)))) * (S / 125000) ≤
      ∑ t : Fin 5, (1 - η) ^ (2 * (5 - 1 - (t : ℕ))) * ((G * η) ^ 2 * σ_N ^ 2 / (σ t) ^ 2) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun t _ ↦ hterm_ge t
  have hnum_sum : ∑ t : Fin 5, (1 - η) ^ (2 * (4 - (t : ℕ))) = 342800821 / 100000000 := by
    rw [Fin.sum_univ_five]; dsimp only [η]; norm_num
  have hpos_rhs : 0 < S / 125000 := by positivity
  nlinarith

end Papers.arxiv_2507_15806
