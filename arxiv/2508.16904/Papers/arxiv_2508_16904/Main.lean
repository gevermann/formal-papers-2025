module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minghong Han, Bingsong Long, Hairong Yuan,
   "Uniqueness of transonic shock solutions in general approximate nozzles for steady potential
   flow", arXiv:2508.16904, https://arxiv.org/abs/2508.16904v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16904.Defs
public import Papers.arxiv_2508_16904.GasDynamics
public import Papers.arxiv_2508_16904.GraphGreen
public import Papers.arxiv_2508_16904.Background
public import Papers.arxiv_2508_16904.HyperbolicUniqueness
public import Papers.arxiv_2508_16904.EllipticComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Headline Results for Steady Potential Flow Transonic Shocks in Approximate Nozzles

Assembles the main results of Han–Long–Yuan (`arXiv:2508.16904`):
- **Lemma 1.1** (`lemma_1_1_sphere`): existence of symmetric background transonic shock solutions
  on `S²` under the sharp non-choking condition.
- **Theorem 3.1** (`theorem_3_1_manifold`, `theorem_3_1_unit_interval`): solvability iff `c₁ = u₁`
  and global uniqueness modulo shock translation and additive potential constant on a general
  axisymmetric Riemannian manifold `[a, b] × S¹` with metric `G = (dx¹)² + n(x¹)² (dx²)²`.
- **Theorem 1.1** (`theorem_1_1_sphere`, `theorem_1_1_sphere_of_sum_le_pi`): specialization to
  the unit 2-sphere `S²`.
- **Remark 3.1** (`theorem_3_1_divergent_nozzle`): automatic non-choking and uniqueness for
  divergent nozzles (`n' > 0`, including `n'' > 0`).
- **Non-vacuity witnesses** (`nonvacuity_sphere_transonic_shock`,
  `nonvacuity_divergent_manifold_transonic_shock`) on genuine curved geometries (`S²` and
  `n(t) = 1 + t + t²` with diatomic gas `γ = 7/5`).
-/

public section

namespace Papers.arxiv_2508_16904

/-! ### Lemma 1.1: Existence of background transonic shock solutions on `S²` -/

/-- Lemma 1.1 (`potential_flow.tex:208-210`) under the sharp non-choking condition:
on the unit 2-sphere `S²`, there exists a subsonic exit speed `u₁ ∈ (0, c_*)` (namely
`bgExitSpeed γ c₀ θ₀ θ₁ Real.sin u₀`) such that for every shock position `θ_b ∈ (θ₀, θ₁)`,
there exists a symmetric background transonic shock solution `φ_b` depending only on `θ`. -/
theorem lemma_1_1_sphere {γ c₀ θ₀ θ₁ u₀ : ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) (hθ₁ : θ₁ < Real.pi)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : SphereNonChokingCondition γ c₀ θ₀ θ₁ u₀) :
    ∃ u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀),
      ∀ θ_b ∈ Set.Ioo θ₀ θ₁,
        ∃ φ_b : ℝ → ℝ,
          IsBackgroundTransonicShockSolution γ c₀ θ₀ θ₁ Real.sin u₀ u₁ θ_b φ_b := by
  have hn := isValidNozzleMetric_sin hθ₀ hθ hθ₁
  have hnc' := (sphereNonChokingCondition_iff γ c₀ θ₀ θ₁ u₀).mp hnc
  refine ⟨bgExitSpeed γ c₀ θ₀ θ₁ Real.sin u₀,
    bgExitSpeed_mem hγ hc₀ hn hu₀ hnc', fun θ_b hθ_b =>
    ⟨bgPotential γ c₀ θ₀ Real.sin u₀ θ_b,
      exists_background_transonic_shock_sphere hγ hc₀ hθ₀ hθ hθ₁ hu₀ hnc hθ_b⟩⟩

/-! ### Theorem 3.1: General axisymmetric Riemannian manifold `[a, b] × S¹` -/

/-- Master uniqueness theorem (Theorem 3.1, `potential_flow.tex:455-458`) on a general
axisymmetric Riemannian manifold `[a, b] × S¹` with metric `G = (dx¹)² + n(x¹)² (dx²)²` under
the sharp non-choking condition `NonChokingCondition γ c₀ a b n u₀`:

1. `u₁ := bgExitSpeed γ c₀ a b n u₀` lies in `(0, c_*)`.
2. For any `c₁ ∈ (0, c_*)`, problem (3.1)–(3.7) admits a transonic shock solution in the sense
   of Definition 3.1 if and only if `c₁ = u₁`.
3. Any transonic shock solution `(x_s, φ)` is unique modulo translation of the shock front
   `x_s ≡ x_b ∈ (a, b)` and an additive potential constant:
   `φ x = bgPotential γ c₀ a n u₀ x_b (x 0) + φ (mkE2 a 0)` on the entire nozzle `[a, b] × ℝ`. -/
theorem theorem_3_1_manifold {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    let u₁ := bgExitSpeed γ c₀ a b n u₀
    u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
    (∀ c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀),
      (∃ x_s φ, IsTransonicShockSolution γ c₀ a b n u₀ c₁ x_s φ) ↔ c₁ = u₁) ∧
    (∀ c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀), ∀ x_s φ,
      IsTransonicShockSolution γ c₀ a b n u₀ c₁ x_s φ →
        c₁ = u₁ ∧
        ∃ x_b ∈ Set.Ioo a b,
          (∀ y : ℝ, x_s y = x_b) ∧
          ∀ x ∈ nozzleStrip a b,
            φ x = bgPotential γ c₀ a n u₀ x_b (x 0) + φ (mkE2 a 0)) := by
  intro u₁
  have hab : a < b := ((isValidNozzleMetric_iff a b n).mp hn).1
  have hu₁_mem : u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀) := bgExitSpeed_mem hγ hc₀ hn hu₀ hnc
  have huniq : ∀ c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀), ∀ x_s φ,
      IsTransonicShockSolution γ c₀ a b n u₀ c₁ x_s φ →
        c₁ = u₁ ∧
        ∃ x_b ∈ Set.Ioo a b,
          (∀ y : ℝ, x_s y = x_b) ∧
          ∀ x ∈ nozzleStrip a b,
            φ x = bgPotential γ c₀ a n u₀ x_b (x 0) + φ (mkE2 a 0) := by
    intro c₁ hc₁ x_s φ hsol
    set φ_sup := bgSupersonicPot γ c₀ a n u₀
    set u_sup := bgSupersonicVel γ c₀ a n u₀
    set u_sub := bgSubsonicVel γ c₀ a n u₀
    have hφsup_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t :=
      fun t ht => contDiffAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc t ht
    have hφsup_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt φ_sup (u_sup t) t :=
      fun t ht => hasDerivAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc t ht
    have hφsup_in : deriv φ_sup a = u₀ := by
      rw [(hφsup_deriv a ⟨le_rfl, hab.le⟩).deriv]
      exact bgSupersonicVel_at_entry hγ hc₀ hn hu₀ hnc
    have hφsup_pde : ∀ x ∈ nozzleStrip a b,
        potentialFlowOp γ c₀ n (fun z => φ_sup (z 0)) x = 0 :=
      fun x hx => potentialFlowOp_bgSupersonicPot hγ hc₀ hn hu₀ hnc x hx
    have hup : ∀ x ∈ closedUpstream a x_s,
        φ x - φ_sup (x 0) = φ (mkE2 a 0) - φ_sup a :=
      hyperbolic_uniqueness_upstream hγ hc₀ hn hu₀ hsol hφsup_cd hφsup_in hφsup_pde
    have hu_sub_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 u_sub t := fun t ht =>
      (contDiffAt_bgSubsonicVel hγ hc₀ hn hu₀ hnc t ht).of_le (by norm_num)
    have hspeeds : ∀ t ∈ Set.Icc a b,
        u_sub t ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
          u_sup t ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) := fun t ht =>
      ⟨bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc t ht, bgSupersonicVel_mem hγ hc₀ hn hu₀ hnc t ht⟩
    have hflux : ∀ t ∈ Set.Icc a b, massFlux γ c₀ (u_sub t) = massFlux γ c₀ (u_sup t) := by
      intro t ht
      have hnt : n t ≠ 0 := (((isValidNozzleMetric_iff a b n).mp hn).2.2 t ht).ne'
      have h1 := massFlux_bgSubsonicVel hγ hc₀ hn hu₀ hnc t ht
      have h2 := massFlux_bgSupersonicVel hγ hc₀ hn hu₀ hnc t ht
      exact mul_right_cancel₀ hnt (h1.trans h2.symm)
    have hpde_b : ∀ x_b ∈ Set.Ioo a b, ∀ x ∈ nozzleStrip a b,
        potentialFlowOp γ c₀ n (fun z => φ_sup x_b + ∫ s in x_b..(z 0), u_sub s) x = 0 := by
      intro x_b hx_b x hx
      have heq : (fun z : E2 => φ_sup x_b + ∫ s in x_b..(z 0), u_sub s) =
          fun z : E2 => bgSubsonicPot γ c₀ a n u₀ x_b (z 0) := by
        funext z
        exact (bgSubsonicPot_def γ c₀ a n u₀ x_b (z 0)).symm
      rw [heq]
      exact potentialFlowOp_bgSubsonicPot hγ hc₀ hn hu₀ hnc x_b ⟨hx_b.1.le, hx_b.2.le⟩ x hx
    have hell := elliptic_comparison_uniqueness hγ hc₀ hn hc₁ hsol
      (fun t ht => ⟨hφsup_cd t ht, hφsup_deriv t ht⟩) hu_sub_cd hspeeds hflux hpde_b hup
    obtain ⟨hc₁_eq, x_b, hx_b, hxs_eq, hdown⟩ := hell
    have hφsup_a : φ_sup a = 0 := by
      change bgSupersonicPot γ c₀ a n u₀ a = 0
      rw [bgSupersonicPot_def, intervalIntegral.integral_same]
    refine ⟨by simpa [u₁, bgExitSpeed_def] using hc₁_eq, x_b, hx_b, hxs_eq, ?_⟩
    intro x hx
    rw [mem_nozzleStrip] at hx
    rw [bgPotential_def]
    by_cases hle : x 0 ≤ x_b
    · simp only [hle, ↓reduceIte]
      have hx_up : x ∈ closedUpstream a x_s := by
        rw [mem_closedUpstream, hxs_eq (x 1)]
        exact ⟨hx.1, hle⟩
      have h1 := hup x hx_up
      rw [hφsup_a, sub_zero] at h1
      linarith
    · simp only [hle, ↓reduceIte]
      have hx_dn : x ∈ closedDownstream b x_s := by
        rw [mem_closedDownstream, hxs_eq (x 1)]
        exact ⟨le_of_not_ge hle, hx.2⟩
      have h2 := hdown x hx_dn
      rw [hφsup_a, sub_zero] at h2
      rw [bgSubsonicPot_def]
      linarith
  refine ⟨hu₁_mem, ?_, huniq⟩
  intro c₁ hc₁
  constructor
  · rintro ⟨x_s, φ, hsol⟩
    exact (huniq c₁ hc₁ x_s φ hsol).1
  · intro hc₁_eq
    subst hc₁_eq
    set x_mid := (a + b) / 2
    have hmid : x_mid ∈ Set.Ioo a b := ⟨by dsimp [x_mid]; linarith, by dsimp [x_mid]; linarith⟩
    have hbg := exists_background_transonic_shock hγ hc₀ hn hu₀ hnc hmid
    rw [isBackgroundTransonicShockSolution_iff] at hbg
    exact ⟨fun _ => x_mid, fun x => bgPotential γ c₀ a n u₀ x_mid (x 0), hbg.2.2⟩

/-- Theorem 3.1 specialized to the paper's unit interval `[0, 1] × S¹`
(`potential_flow.tex:455-458`). -/
theorem theorem_3_1_unit_interval {γ c₀ u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hn : IsValidNozzleMetric 0 1 n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ 0 1 n u₀) :
    let u₁ := bgExitSpeed γ c₀ 0 1 n u₀
    u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
    (∀ c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀),
      (∃ x_s φ, IsTransonicShockSolution γ c₀ 0 1 n u₀ c₁ x_s φ) ↔ c₁ = u₁) ∧
    (∀ c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀), ∀ x_s φ,
      IsTransonicShockSolution γ c₀ 0 1 n u₀ c₁ x_s φ →
        c₁ = u₁ ∧
        ∃ x_b ∈ Set.Ioo (0 : ℝ) 1,
          (∀ y : ℝ, x_s y = x_b) ∧
          ∀ x ∈ nozzleStrip 0 1,
            φ x = bgPotential γ c₀ 0 n u₀ x_b (x 0) + φ (mkE2 0 0)) :=
  theorem_3_1_manifold hγ hc₀ hn hu₀ hnc

/-! ### Theorem 1.1: Main theorem on the unit 2-sphere `S²` -/

/-- Theorem 1.1 (Main theorem, `potential_flow.tex:230-234`) on the unit 2-sphere `S²` under the
sharp non-choking condition `SphereNonChokingCondition γ c₀ θ₀ θ₁ u₀`. -/
theorem theorem_1_1_sphere {γ c₀ θ₀ θ₁ u₀ : ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) (hθ₁ : θ₁ < Real.pi)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : SphereNonChokingCondition γ c₀ θ₀ θ₁ u₀) :
    let u₁ := bgExitSpeed γ c₀ θ₀ θ₁ Real.sin u₀
    u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
    (∀ cθ₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀),
      (∃ θ_s φ, IsSphereTransonicShockSolution γ c₀ θ₀ θ₁ u₀ cθ₁ θ_s φ) ↔ cθ₁ = u₁) ∧
    (∀ cθ₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀), ∀ θ_s φ,
      IsSphereTransonicShockSolution γ c₀ θ₀ θ₁ u₀ cθ₁ θ_s φ →
        cθ₁ = u₁ ∧
        ∃ θ_b ∈ Set.Ioo θ₀ θ₁,
          (∀ y : ℝ, θ_s y = θ_b) ∧
          ∀ x ∈ nozzleStrip θ₀ θ₁,
            φ x = bgPotential γ c₀ θ₀ Real.sin u₀ θ_b (x 0) + φ (mkE2 θ₀ 0)) := by
  have hn := isValidNozzleMetric_sin hθ₀ hθ hθ₁
  have hnc' := (sphereNonChokingCondition_iff γ c₀ θ₀ θ₁ u₀).mp hnc
  simpa only [isSphereTransonicShockSolution_iff] using
    theorem_3_1_manifold hγ hc₀ hn hu₀ hnc'

/-- Theorem 1.1 on the unit 2-sphere `S²` under the purely geometric condition `θ₀ + θ₁ ≤ π`
(equivalently `sin θ₀ ≤ sin θ₁`), which automatically guarantees non-choking for every
supersonic entry speed `u₀ ∈ (c_*, u_max)`. -/
theorem theorem_1_1_sphere_of_sum_le_pi {γ c₀ θ₀ θ₁ u₀ : ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) (hsum : θ₀ + θ₁ ≤ Real.pi)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) :
    let u₁ := bgExitSpeed γ c₀ θ₀ θ₁ Real.sin u₀
    u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
    (∀ cθ₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀),
      (∃ θ_s φ, IsSphereTransonicShockSolution γ c₀ θ₀ θ₁ u₀ cθ₁ θ_s φ) ↔ cθ₁ = u₁) ∧
    (∀ cθ₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀), ∀ θ_s φ,
      IsSphereTransonicShockSolution γ c₀ θ₀ θ₁ u₀ cθ₁ θ_s φ →
        cθ₁ = u₁ ∧
        ∃ θ_b ∈ Set.Ioo θ₀ θ₁,
          (∀ y : ℝ, θ_s y = θ_b) ∧
          ∀ x ∈ nozzleStrip θ₀ θ₁,
            φ x = bgPotential γ c₀ θ₀ Real.sin u₀ θ_b (x 0) + φ (mkE2 θ₀ 0)) := by
  have hθ₁ : θ₁ < Real.pi := by linarith
  have hnc := sphereNonChokingCondition_of_sum_le_pi hγ hc₀ hθ₀ hθ hsum hu₀
  exact theorem_1_1_sphere hγ hc₀ hθ₀ hθ hθ₁ hu₀ hnc

/-! ### Remark 3.1: Divergent approximate nozzles (`n' > 0`) -/

/-- Remark 3.1 (`potential_flow.tex:460-462`): for an expanding/divergent approximate nozzle
on `[0, 1] × S¹` satisfying `n' > 0` on `[0, 1]` (such as the negative-curvature nozzles with
`n' > 0, n'' > 0`), the non-choking condition holds automatically for every supersonic entry
speed `u₀ ∈ (c_*, u_max)`, so Theorem 3.1 applies directly. -/
theorem theorem_3_1_divergent_nozzle {γ c₀ u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hn : IsValidNozzleMetric 0 1 n)
    (hderiv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < deriv n t)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) :
    let u₁ := bgExitSpeed γ c₀ 0 1 n u₀
    u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
    (∀ c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀),
      (∃ x_s φ, IsTransonicShockSolution γ c₀ 0 1 n u₀ c₁ x_s φ) ↔ c₁ = u₁) ∧
    (∀ c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀), ∀ x_s φ,
      IsTransonicShockSolution γ c₀ 0 1 n u₀ c₁ x_s φ →
        c₁ = u₁ ∧
        ∃ x_b ∈ Set.Ioo (0 : ℝ) 1,
          (∀ y : ℝ, x_s y = x_b) ∧
          ∀ x ∈ nozzleStrip 0 1,
            φ x = bgPotential γ c₀ 0 n u₀ x_b (x 0) + φ (mkE2 0 0)) := by
  have hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, n 0 ≤ n t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact le_rfl
    · have hcont : ContinuousOn n (Set.Icc 0 t) := fun s hs =>
        (((isValidNozzleMetric_iff 0 1 n).mp hn).2.1 s
          ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ n (Set.Ioo 0 t) := fun s hs =>
        ((((isValidNozzleMetric_iff 0 1 n).mp hn).2.1 s
          ⟨hs.1.le, hs.2.le.trans ht.2⟩).differentiableAt (by norm_num)).differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope n hpos hcont hdiff
      have hdc : 0 < deriv n c := hderiv_pos c ⟨hc.1.le, hc.2.le.trans ht.2⟩
      rw [hslope, sub_zero, div_pos_iff_of_pos_right hpos] at hdc
      linarith
  have hnc := nonChokingCondition_of_ge_entry hγ hc₀ hn hu₀ hge
  exact theorem_3_1_unit_interval hγ hc₀ hn hu₀ hnc

/-! ### Non-vacuity witnesses on genuine curved nozzles -/

/-- Non-vacuity witness for Theorem 1.1 on the unit 2-sphere `S²` (positive Gaussian curvature
`K = 1`) with diatomic gas `γ = 7/5`, `c₀ = 1`, `θ₀ = π/4 < π/2 < 3π/4 = θ₁`, `u₀ = 1`,
exhibiting a genuine transonic shock solution with shock at the equator `θ_b = π/2`. -/
theorem nonvacuity_sphere_transonic_shock :
    let γ : ℝ := 7 / 5
    let c₀ : ℝ := 1
    let θ₀ : ℝ := Real.pi / 4
    let θ₁ : ℝ := 3 * Real.pi / 4
    let u₀ : ℝ := 1
    1 < γ ∧ 0 < c₀ ∧ 0 < θ₀ ∧ θ₀ < Real.pi / 2 ∧ Real.pi / 2 < θ₁ ∧ θ₁ < Real.pi ∧
    u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) ∧
    SphereNonChokingCondition γ c₀ θ₀ θ₁ u₀ ∧
    ∃ u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀),
      ∃ θ_s φ, IsSphereTransonicShockSolution γ c₀ θ₀ θ₁ u₀ u₁ θ_s φ := by
  intro γ c₀ θ₀ θ₁ u₀
  have hγ : 1 < γ := by norm_num [γ]
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ₀ : 0 < θ₀ := by positivity
  have hθ₀_half : θ₀ < Real.pi / 2 := by dsimp [θ₀]; linarith
  have hhalf_θ₁ : Real.pi / 2 < θ₁ := by dsimp [θ₁]; linarith
  have hθ₁ : θ₁ < Real.pi := by dsimp [θ₁]; linarith
  have hsum : θ₀ + θ₁ ≤ Real.pi := by dsimp [θ₀, θ₁]; linarith
  have hcs_sq : critSonicSpeed γ c₀ ^ 2 = 5 / 6 := by
    rw [critSonicSpeed_sq hγ]; norm_num [γ, c₀]
  have hmax_sq : maxSpeed γ c₀ ^ 2 = 5 := by
    rw [maxSpeed_sq hγ]; norm_num [γ, c₀]
  have hcs_pos : 0 < critSonicSpeed γ c₀ := critSonicSpeed_pos hγ hc₀
  have hmax_pos : 0 < maxSpeed γ c₀ := maxSpeed_pos hγ hc₀
  have hu₀_gt : critSonicSpeed γ c₀ < u₀ := by
    nlinarith [hcs_sq, hcs_pos]
  have hu₀_lt : u₀ < maxSpeed γ c₀ := by
    nlinarith [hmax_sq, hmax_pos]
  have hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) := ⟨hu₀_gt, hu₀_lt⟩
  have hnc := sphereNonChokingCondition_of_sum_le_pi hγ hc₀ hθ₀ (by linarith) hsum hu₀
  have hmain := theorem_1_1_sphere hγ hc₀ hθ₀ (by linarith) hθ₁ hu₀ hnc
  refine ⟨hγ, hc₀, hθ₀, hθ₀_half, hhalf_θ₁, hθ₁, hu₀, hnc,
    bgExitSpeed γ c₀ θ₀ θ₁ Real.sin u₀, hmain.1, ?_⟩
  exact (hmain.2.1 _ hmain.1).mpr rfl

/-- Non-vacuity witness for Theorem 3.1 and Remark 3.1 on a genuinely curved divergent nozzle
`M = [0, 1] × S¹` with `n(t) = 1 + t + t²` (`n > 0`, `n' > 0`, `n'' = 2 > 0`, negative
Gaussian curvature `K(t) = -2 / (1 + t + t²) < 0`), diatomic gas `γ = 7/5`, `c₀ = 1`,
`u₀ = 1`. -/
theorem nonvacuity_divergent_manifold_transonic_shock :
    let γ : ℝ := 7 / 5
    let c₀ : ℝ := 1
    let u₀ : ℝ := 1
    let n : ℝ → ℝ := fun t => 1 + t + t ^ 2
    1 < γ ∧ 0 < c₀ ∧ IsValidNozzleMetric 0 1 n ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < deriv n t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < deriv (deriv n) t) ∧
    u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) ∧
    ∃ u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀),
      ∃ x_s φ, IsTransonicShockSolution γ c₀ 0 1 n u₀ u₁ x_s φ := by
  intro γ c₀ u₀ n
  have hγ : 1 < γ := by norm_num [γ]
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hn_cd : ContDiff ℝ 2 n :=
    (contDiff_const.add contDiff_id).add (contDiff_id.pow 2)
  have hn : IsValidNozzleMetric 0 1 n := by
    rw [isValidNozzleMetric_iff]
    refine ⟨zero_lt_one, fun t _ => hn_cd.contDiffAt, fun t ht => ?_⟩
    dsimp [n]
    nlinarith [ht.1]
  have hderiv1 : ∀ t : ℝ, HasDerivAt n (1 + 2 * t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact h1.add h2
  have hderiv1_eq : deriv n = fun t => 1 + 2 * t := by
    funext t
    exact (hderiv1 t).deriv
  have hderiv1_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < deriv n t := by
    intro t ht
    rw [hderiv1_eq]
    linarith [ht.1]
  have hderiv2_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < deriv (deriv n) t := by
    intro t _
    rw [hderiv1_eq]
    have h : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
      have h2 := (hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)
      simpa using h2.const_add (1 : ℝ)
    rw [h.deriv]
    norm_num
  have hcs_sq : critSonicSpeed γ c₀ ^ 2 = 5 / 6 := by
    rw [critSonicSpeed_sq hγ]; norm_num [γ, c₀]
  have hmax_sq : maxSpeed γ c₀ ^ 2 = 5 := by
    rw [maxSpeed_sq hγ]; norm_num [γ, c₀]
  have hcs_pos : 0 < critSonicSpeed γ c₀ := critSonicSpeed_pos hγ hc₀
  have hmax_pos : 0 < maxSpeed γ c₀ := maxSpeed_pos hγ hc₀
  have hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) :=
    ⟨by nlinarith [hcs_sq, hcs_pos], by nlinarith [hmax_sq, hmax_pos]⟩
  have hmain := theorem_3_1_divergent_nozzle hγ hc₀ hn hderiv1_pos hu₀
  refine ⟨hγ, hc₀, hn, hderiv1_pos, hderiv2_pos, hu₀,
    bgExitSpeed γ c₀ 0 1 n u₀, hmain.1, ?_⟩
  exact (hmain.2.1 _ hmain.1).mpr rfl

end Papers.arxiv_2508_16904
