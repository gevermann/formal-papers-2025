module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Globally
   Finite time and Globally Fixed-time stable Dynamical Systems for solving Inverse
   Quasi-variational inequality problems", arXiv:2503.04590, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2503_04590.DiffInclusion
public import Papers.arxiv_2503_04590.FixedTime

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Consistent Forward-Euler Discretization (`arXiv:2503.04590`, Sections 5.2–5.3)

Formalization of Theorems 5.2 (`\label{tr4}`), Theorem 5.3 (`\label{eq29}`), and Remark 5.1
(`\label{eq30}`) (lines 715–764 of `main.tex`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `IsDiffInclusionEulerSeq`: forward-Euler scheme `u_{n+1} ∈ u_n + λ Υ(u_n)` (`\label{eq24}`).
- `gargDiscretizationBound`: discrete trigonometric error envelope with strict horizon
  `n < ν π / (2 √(s₁ s₂) λ)` (repaired from `n ≤ ⌈ν π / (2 λ √(s₁ s₂))⌉`; see
  `README.md#formalization-notes`).
- `IsStrongSetValuedLyapunovDissipation`: strong set-valued Clarke–Lyapunov dissipation
  `⟪z, v⟫_ℝ ≤ -(s₁ V(u)^{1 - 1/ν} + s₂ V(u)^{1 + 1/ν})` for all `v ∈ Υ(u)` and
  `z ∈ ∂_c V(u)`.
- `garg_diffInclusion_euler_consistent` (**Theorem 5.2, `\label{tr4}`**, citing Garg et al. 2021):
  under the hypotheses of Theorem 5.1 together with quadratic lower growth `V(u) ≥ c ‖u - ū‖²`
  (`c > 0`), for every `u₀` and `ε > 0` there exists `λ* > 0` such that every forward-Euler
  trajectory with `λ ∈ (0, λ*]` satisfies `‖u_n - ū‖ < gargDiscretizationBound c s₁ s₂ ν λ ε n`
  for all `n ≥ 1`.
- `fixedTimeEulerStep`, `fixedTimeEulerSeq`, `fixedTimeEulerSeq_consistent_of_beta`, and
  `fixedTimeEulerSeq_consistent_of_assumptionA` (**Theorem 5.3, `\label{eq29}`**): consistent
  discretization and discrete fixed-time convergence envelope for the IQVIP dynamical system.
- `fixedTimeVarStepEulerSeq` (**Remark 5.1, `\label{eq30}`**): variable-stepsize forward-Euler
  iteration `u_{n+1} = u_n - λ_n ψ(u_n)(f(u_n) - P_{Φ(u_n)}(f(u_n) - α u_n))`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2503_04590

/-! ### 1. Forward-Euler Discretization and Discrete Error Envelope (Section 5.2) -/

section EulerDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward-Euler discretization sequence `u_{n+1} ∈ u_n + λ Υ(u_n)` (`\label{eq24}`,
lines 716–719 of `main.tex`) for the differential inclusion `\dot{u} ∈ Υ(u)` starting at `u₀`.
-/
def IsDiffInclusionEulerSeq (Υ : H → Set H) (lam : ℝ) (u₀ : H) (u : ℕ → H) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, ∃ v ∈ Υ (u n), u (n + 1) = u n + lam • v

/-- Characterization of `IsDiffInclusionEulerSeq`. -/
@[simp, grind =]
theorem isDiffInclusionEulerSeq_iff {Υ : H → Set H} {lam : ℝ} {u₀ : H} {u : ℕ → H} :
    IsDiffInclusionEulerSeq Υ lam u₀ u ↔
      u 0 = u₀ ∧ ∀ n : ℕ, ∃ v ∈ Υ (u n), u (n + 1) = u n + lam • v :=
  Iff.rfl

/-- Discrete error upper bound (Theorem 5.2, `\label{tr4}`, lines 733–738 of `main.tex`) with
strict horizon `(n : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam)`.
-/
noncomputable def gargDiscretizationBound (c s₁ s₂ ν lam eps : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam) then
    (1 / Real.sqrt c) *
      (Real.sqrt (s₁ / s₂) *
        Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ))) ^ (ν / 2) + eps
  else
    eps

/-- Definitional unfolding of `gargDiscretizationBound`. -/
theorem gargDiscretizationBound_def (c s₁ s₂ ν lam eps : ℝ) (n : ℕ) :
    gargDiscretizationBound c s₁ s₂ ν lam eps n =
      if (n : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam) then
        (1 / Real.sqrt c) *
          (Real.sqrt (s₁ / s₂) *
            Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ))) ^ (ν / 2) + eps
      else
        eps :=
  rfl

/-- `gargDiscretizationBound` is strictly positive whenever `0 < c, s₁, s₂, ν, lam, eps`. -/
theorem gargDiscretizationBound_pos {c s₁ s₂ ν lam eps : ℝ}
    (hc : 0 < c) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 0 < ν) (hlam : 0 < lam) (heps : 0 < eps)
    (n : ℕ) :
    0 < gargDiscretizationBound c s₁ s₂ ν lam eps n := by
  rw [gargDiscretizationBound_def]
  split_ifs with hn
  · have hsq_pos : 0 < Real.sqrt (s₁ * s₂) := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
    have harg_pos : 0 < Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ) := by
      rw [lt_div_iff₀ (mul_pos (mul_pos zero_lt_two hsq_pos) hlam)] at hn
      have h1 : (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ) < Real.pi / 2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hν zero_lt_two]
        linarith
      linarith
    have harg_le : Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ) ≤ Real.pi / 2 := by
      have : 0 ≤ (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ) := by positivity
      linarith
    have htan_nn :
        0 ≤ Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ)) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two harg_pos.le harg_le
    have hterm_nn :
        0 ≤ (1 / Real.sqrt c) *
          (Real.sqrt (s₁ / s₂) *
            Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ))) ^ (ν / 2) := by
      have _ := hc
      positivity
    linarith
  · exact heps

/-- For steps `n` with `Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam) ≤ n`,
`gargDiscretizationBound` simplifies to `eps`. -/
theorem gargDiscretizationBound_of_ge {c s₁ s₂ ν lam eps : ℝ} {n : ℕ}
    (hn : Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam) ≤ (n : ℝ)) :
    gargDiscretizationBound c s₁ s₂ ν lam eps n = eps := by
  rw [gargDiscretizationBound_def, ite_eq_right_iff]
  intro hlt
  exact absurd hn (not_le_of_gt hlt)

/-- Strong set-valued Clarke–Lyapunov dissipation bound (Garg et al. 2021, `arXiv:1908.03517v4`,
Definition 4 / Theorem 2): every velocity `v ∈ Υ(u)` and every Clarke generalized gradient
`z ∈ ∂_c V(u)` satisfy `⟪z, v⟫_ℝ ≤ -(s₁ V(u)^{1 - 1/ν} + s₂ V(u)^{1 + 1/ν})`.
For single-valued `Υ(u) = {T(u)}` with smooth `V` (Theorem 5.3), this coincides with the bound on
`diffInclusionLieDerivSet Υ V u`; for general set-valued `Υ`, it guarantees that every
forward-Euler selection `u_{n+1} ∈ u_n + λ Υ(u_n)` decreases `V`.
-/
def IsStrongSetValuedLyapunovDissipation (Υ : H → Set H) (V : H → ℝ) (uBar : H)
    (s₁ s₂ ν : ℝ) : Prop :=
  ∀ u : H, u ≠ uBar → ∀ v ∈ Υ u, ∀ z ∈ VariationalAnalysis.clarkeGradSubdiff V u,
    ⟪z, v⟫_ℝ ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν))

/-- `IsStrongSetValuedLyapunovDissipation` implies the generalized Lie derivative bound on
`diffInclusionLieDerivSet Υ V u` whenever `V` is locally Lipschitz. -/
theorem IsStrongSetValuedLyapunovDissipation.mem_diffInclusionLieDerivSet_le [CompleteSpace H]
    {Υ : H → Set H} {V : H → ℝ} {uBar : H} {s₁ s₂ ν : ℝ}
    (hV_lip : LocallyLipschitz V)
    (hdiss : IsStrongSetValuedLyapunovDissipation Υ V uBar s₁ s₂ ν)
    {u : H} (hu : u ≠ uBar) {w : ℝ} (hw : w ∈ diffInclusionLieDerivSet Υ V u) :
    w ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν)) := by
  obtain ⟨v, hv, hz_eq⟩ := hw
  obtain ⟨K, U, hU, hlip⟩ := hV_lip u
  have hloc_at : VariationalAnalysis.IsLocallyLipschitzWithAt (K : ℝ) V u :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨U, hU, hlip⟩
  obtain ⟨z, hz⟩ := hloc_at.nonempty_clarkeGradSubdiff
  rw [← hz_eq z hz]
  exact hdiss u hu v hv z hz

/-- For a single-valued vector field `Υ(u) = {T(u)}` and a continuously Fréchet differentiable
Lyapunov function `V` with gradient `g`, `IsStrongSetValuedLyapunovDissipation` reduces to
`⟪g u, T u⟫_ℝ ≤ -(s₁ V(u)^{1 - 1/ν} + s₂ V(u)^{1 + 1/ν})`. -/
theorem isStrongSetValuedLyapunovDissipation_singleton_of_hasFDerivAt [CompleteSpace H]
    {T g : H → H} {V : H → ℝ} {uBar : H} {s₁ s₂ ν : ℝ}
    (hV : ∀ u : H, HasFDerivAt V (innerSL ℝ (g u)) u) (hg : Continuous g)
    (hdiss : ∀ u : H, u ≠ uBar →
      ⟪g u, T u⟫_ℝ ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν))) :
    IsStrongSetValuedLyapunovDissipation (fun u ↦ {T u}) V uBar s₁ s₂ ν := by
  intro u hu v hv z hz
  rw [Set.mem_singleton_iff] at hv
  have hstrict : HasStrictFDerivAt V (innerSL ℝ (g u)) u :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall hV)
      ((innerSL ℝ).continuous.continuousAt.comp hg.continuousAt)
  have hsub_eq : VariationalAnalysis.clarkeGradSubdiff V u = {g u} := by
    ext w
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, hstrict.clarkeSubdiff_eq_singleton,
      Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 : innerSL ℝ w = innerSL ℝ (g u) := h
      exact (InnerProductSpace.toDual ℝ H).injective h1
    · rintro rfl
      rfl
  rw [hsub_eq, Set.mem_singleton_iff] at hz
  rw [hv, hz]
  exact hdiss u hu

end EulerDefinitions

/-! ### 2. Sublevel Invariance and Piecewise-Linear Euler Interpolation -/

section EulerCompactnessAndInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Every sublevel set `{x : H | V x ≤ M}` of a continuous radially unbounded function on a
proper space is compact. -/
private lemma isCompact_sublevel_of_radiallyUnbounded [ProperSpace H] {uBar : H} {V : H → ℝ}
    (hV_cont : Continuous V) (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uBar + x)))
    (M : ℝ) :
    IsCompact {x : H | V x ≤ M} := by
  obtain ⟨r, _, hr⟩ := hV_rad (M + 1)
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hV_cont continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall uBar]
  refine ⟨max r 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  change V x ≤ M at hx
  by_contra hgt
  push Not at hgt
  have hgt_r : r < ‖x - uBar‖ := (le_max_left r 0).trans_lt hgt
  have hM := hr (x - uBar) hgt_r.le
  dsimp only at hM
  rw [add_sub_cancel] at hM
  linarith

/-- Positive forward invariance of any positive Lyapunov sublevel `{x : H | V x ≤ M}` (`M > 0`)
under small-stepsize forward-Euler steps `x ↦ x + lam • v` (`v ∈ Υ x`) in finite dimensions. -/
private lemma sublevel_forward_invariant [FiniteDimensional ℝ H] {Υ : H → Set H} {uBar : H}
    {V : H → ℝ} {s₁ s₂ ν M : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν) (hM : 0 < M)
    (hV_zero : V uBar = 0)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uBar + x)))
    (hV_lip : LocallyLipschitz V)
    (hV_diss : IsStrongSetValuedLyapunovDissipation Υ V uBar s₁ s₂ ν) :
    ∃ lamStar > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lamStar →
      ∀ x : H, V x ≤ M → ∀ v ∈ Υ x, V (x + lam • v) ≤ M := by
  have hV_cont : Continuous V := hV_lip.continuous
  let K_outer : Set H := {x : H | V x ≤ M + 1}
  have hK_outer : IsCompact K_outer :=
    isCompact_sublevel_of_radiallyUnbounded hV_cont hV_rad (M + 1)
  obtain ⟨M_Υ, hM_Υ_nn, hM_Υ⟩ :=
    hΥ.2.2.2.exists_bound_on_isCompact hK_outer
  have hball_V : ∀ x ∈ K_outer, ∃ K : ℝ≥0, ∃ r > (0 : ℝ),
      LipschitzOnWith K V (Metric.ball x r) := by
    intro x _
    obtain ⟨K, U, hU, hlip⟩ := hV_lip x
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨K, r, hr, hlip.mono hsub⟩
  choose KV rV hrV hlipV using hball_V
  let ι := {x : H // x ∈ K_outer}
  obtain ⟨S_cov, hS_cov⟩ := hK_outer.elim_finite_subcover
    (fun i : ι ↦ Metric.ball i.1 (rV i.1 i.2 / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrV x hx))⟩)
  let δ_V : ℝ := if hS : S_cov.Nonempty then
    S_cov.inf' hS fun i ↦ rV i.1 i.2 / 2 else 1
  have hδ_V_pos : 0 < δ_V := by
    dsimp [δ_V]
    split_ifs with hS
    · exact (Finset.lt_inf'_iff hS).mpr fun i _ ↦ half_pos (hrV i.1 i.2)
    · exact zero_lt_one
  let LV : ℝ := if hS : S_cov.Nonempty then
    S_cov.sup' hS fun i ↦ (KV i.1 i.2 : ℝ) else 0
  have hLV_nn : 0 ≤ LV := by
    dsimp [LV]
    split_ifs with hS
    · obtain ⟨i₀, hi₀⟩ := hS
      exact (KV i₀.1 i₀.2).2.trans (Finset.le_sup' (fun i : ι ↦ (KV i.1 i.2 : ℝ)) hi₀)
    · exact le_rfl
  have hV_step_lip : ∀ x ∈ K_outer, ∀ y : H, dist y x < δ_V → |V y - V x| ≤ LV * dist y x := by
    intro x hx y hyx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hS_cov hx)
    have hS : S_cov.Nonempty := ⟨i, hi⟩
    rw [Metric.mem_ball] at hxi
    have hδ_eq : δ_V = S_cov.inf' hS fun j ↦ rV j.1 j.2 / 2 := by simp [δ_V, hS]
    have hri : δ_V ≤ rV i.1 i.2 / 2 := hδ_eq.trans_le (Finset.inf'_le _ hi)
    have hxi_ball : x ∈ Metric.ball i.1 (rV i.1 i.2) := by
      rw [Metric.mem_ball]; linarith [half_pos (hrV i.1 i.2)]
    have hyi_ball : y ∈ Metric.ball i.1 (rV i.1 i.2) := by
      rw [Metric.mem_ball]
      calc dist y i.1 ≤ dist y x + dist x i.1 := dist_triangle y x i.1
        _ < δ_V + rV i.1 i.2 / 2 := add_lt_add hyx hxi
        _ ≤ rV i.1 i.2 := by linarith
    have hd := (hlipV i.1 i.2).dist_le_mul y hyi_ball x hxi_ball
    rw [Real.dist_eq] at hd
    have hLV_eq : LV = S_cov.sup' hS fun j ↦ (KV j.1 j.2 : ℝ) := by simp [LV, hS]
    have hKi : (KV i.1 i.2 : ℝ) ≤ LV :=
      hLV_eq ▸ Finset.le_sup' (fun j : ι ↦ (KV j.1 j.2 : ℝ)) hi
    exact hd.trans (mul_le_mul_of_nonneg_right hKi dist_nonneg)
  let A_ann : Set H := {x : H | M / 2 ≤ V x ∧ V x ≤ M}
  have hA_compact : IsCompact A_ann :=
    hK_outer.of_isClosed_subset
      ((isClosed_le continuous_const hV_cont).inter (isClosed_le hV_cont continuous_const))
      fun x hx ↦ show V x ≤ M + 1 by linarith [hx.2]
  let d_rate : ℝ := s₁ * (M / 2) ^ (1 - 1 / ν) + s₂ * (M / 2) ^ (1 + 1 / ν)
  have hd_pos : 0 < d_rate := by positivity
  have hloc_ann : ∀ x ∈ A_ann, ∃ δx > (0 : ℝ),
      ∀ u ∈ Metric.ball x δx, ∀ v ∈ Υ u, ∀ y ∈ Metric.ball x δx,
        ∀ z ∈ VariationalAnalysis.clarkeGradSubdiff V y, ⟪z, v⟫_ℝ ≤ -d_rate / 2 := by
    intro x hx
    have hx_ne : x ≠ uBar := fun heq ↦ by
      have : V x = 0 := by simp [heq, hV_zero]
      linarith [hx.1]
    have hν_pos : 0 < ν := zero_lt_one.trans hν
    have hexp1_nn : 0 ≤ 1 - 1 / ν := by
      have : 1 / ν ≤ 1 := (div_le_one hν_pos).mpr hν.le
      linarith
    have hexp2_nn : 0 ≤ 1 + 1 / ν := by positivity
    have hrate_x : d_rate ≤ s₁ * V x ^ (1 - 1 / ν) + s₂ * V x ^ (1 + 1 / ν) := by
      dsimp [d_rate]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx.1 hexp1_nn) hs₁.le)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx.1 hexp2_nn) hs₂.le)
    by_contra hno
    push Not at hno
    have hseq : ∀ k : ℕ, ∃ u ∈ Metric.ball x (1 / ((k : ℝ) + 1)),
        ∃ v ∈ Υ u, ∃ y ∈ Metric.ball x (1 / ((k : ℝ) + 1)),
          ∃ z ∈ VariationalAnalysis.clarkeGradSubdiff V y, -d_rate / 2 < ⟪z, v⟫_ℝ := fun k ↦
      hno (1 / ((k : ℝ) + 1)) (by positivity)
    choose u_k hu_k v_k hv_k y_k hy_k z_k hz_k hgt_k using hseq
    obtain ⟨Kv, Uv, hUv, hlip_Uv⟩ := hV_lip x
    obtain ⟨rv, hrv, hsub_Uv⟩ := Metric.mem_nhds_iff.mp hUv
    have hKv_at : ∀ y ∈ Metric.ball x rv,
        VariationalAnalysis.IsLocallyLipschitzWithAt (Kv : ℝ) V y := fun y hy ↦
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
        ⟨Metric.ball x rv, Metric.isOpen_ball.mem_nhds hy, hlip_Uv.mono hsub_Uv⟩
    have h_one_div : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu_tendsto : Tendsto u_k atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hu_k k).le) ?_
      simpa only [one_div] using h_one_div
    have hy_tendsto : Tendsto y_k atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hy_k k).le) ?_
      simpa only [one_div] using h_one_div
    obtain ⟨r_out, hr_out_pos, hr_out_sub⟩ := Metric.mem_nhds_iff.mp
      (hV_cont.continuousAt.preimage_mem_nhds
        (Iic_mem_nhds (show V x < M + 1 by linarith [hx.2])))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_tendsto r_out hr_out_pos
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hy_tendsto rv hrv
    let N_off : ℕ := max N₀ N₁
    have hv_bdd : ∀ k : ℕ, v_k (k + N_off) ∈ Metric.closedBall (0 : H) M_Υ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu_out : u_k (k + N_off) ∈ K_outer :=
        hr_out_sub (Metric.mem_ball.mpr (hN₁ (k + N_off) ((le_max_right N₀ N₁).trans
          (Nat.le_add_left N_off k))))
      exact hM_Υ (u_k (k + N_off)) hu_out (v_k (k + N_off)) (hv_k (k + N_off))
    have hz_bdd : ∀ k : ℕ, z_k (k + N_off) ∈ Metric.closedBall (0 : H) (Kv : ℝ) := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy_rv : y_k (k + N_off) ∈ Metric.ball x rv :=
        Metric.mem_ball.mpr (hN₀ (k + N_off) ((le_max_left N₀ N₁).trans
          (Nat.le_add_left N_off k)))
      exact (hKv_at _ hy_rv).norm_le_of_mem_clarkeGradSubdiff (hz_k (k + N_off))
    have hcomp_prod :
        IsCompact (Metric.closedBall (0 : H) M_Υ ×ˢ Metric.closedBall (0 : H) (Kv : ℝ)) :=
      (isCompact_closedBall (0 : H) M_Υ).prod (isCompact_closedBall (0 : H) (Kv : ℝ))
    obtain ⟨⟨v₀, z₀⟩, _, φ, hφ_mono, hφ_lim⟩ :=
      hcomp_prod.tendsto_subseq (x := fun k ↦ (v_k (k + N_off), z_k (k + N_off)))
        fun k ↦ ⟨hv_bdd k, hz_bdd k⟩
    have hv_lim : Tendsto (fun k ↦ v_k (φ k + N_off)) atTop (𝓝 v₀) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hz_lim : Tendsto (fun k ↦ z_k (φ k + N_off)) atTop (𝓝 z₀) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hφ_off : Tendsto (fun k ↦ φ k + N_off) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N_off) hφ_mono.tendsto_atTop
    have hu_sub : Tendsto (fun k ↦ u_k (φ k + N_off)) atTop (𝓝 x) :=
      hu_tendsto.comp hφ_off
    have hv₀_mem : v₀ ∈ Υ x :=
      hΥ.2.2.1.mem_of_tendsto hu_sub hv_lim fun k ↦ hv_k (φ k + N_off)
    have hy_sub : Tendsto (fun k ↦ y_k (φ k + N_off)) atTop (𝓝 x) :=
      hy_tendsto.comp hφ_off
    have hz₀_mem : z₀ ∈ VariationalAnalysis.clarkeGradSubdiff V x :=
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto ⟨Kv, hKv_at x (Metric.mem_ball_self hrv)⟩
        hy_sub hz_lim (Eventually.of_forall fun k ↦ hz_k (φ k + N_off))
    have hinner_lim : Tendsto (fun k ↦ ⟪z_k (φ k + N_off), v_k (φ k + N_off)⟫_ℝ) atTop
        (𝓝 ⟪z₀, v₀⟫_ℝ) :=
      hz_lim.inner hv_lim
    have hge : -d_rate / 2 ≤ ⟪z₀, v₀⟫_ℝ :=
      ge_of_tendsto' hinner_lim fun k ↦ (hgt_k (φ k + N_off)).le
    have hle : ⟪z₀, v₀⟫_ℝ ≤ -d_rate := (hV_diss x hx_ne v₀ hv₀_mem z₀ hz₀_mem).trans (by linarith)
    linarith
  choose δx hδx_pos hδx using hloc_ann
  let ιA := {x : H // x ∈ A_ann}
  obtain ⟨SA, hSA⟩ := hA_compact.elim_finite_subcover
    (fun i : ιA ↦ Metric.ball i.1 (δx i.1 i.2 / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδx_pos x hx))⟩)
  let δ_ann : ℝ := if hS : SA.Nonempty then SA.inf' hS fun i ↦ δx i.1 i.2 / 2 else 1
  have hδ_ann_pos : 0 < δ_ann := by
    dsimp [δ_ann]
    split_ifs with hS
    · exact (Finset.lt_inf'_iff hS).mpr fun i _ ↦ half_pos (hδx_pos i.1 i.2)
    · exact zero_lt_one
  let lamStar : ℝ := min (min δ_V δ_ann / (2 * (M_Υ + 1))) (M / (2 * (LV * M_Υ + 1)))
  have hlamStar_pos : 0 < lamStar := by
    dsimp [lamStar]
    positivity
  refine ⟨lamStar, hlamStar_pos, fun lam hlam_pos hlam_le x hxM v hv ↦ ?_⟩
  have hv_norm : ‖v‖ ≤ M_Υ := hM_Υ x (show V x ≤ M + 1 by linarith) v hv
  have hstep_dist : dist (x + lam • v) x ≤ lam * M_Υ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
    exact mul_le_mul_of_nonneg_left hv_norm hlam_pos.le
  have hstep_lt_min : dist (x + lam • v) x < min δ_V δ_ann := by
    have h1 : lam ≤ min δ_V δ_ann / (2 * (M_Υ + 1)) := hlam_le.trans (min_le_left _ _)
    calc dist (x + lam • v) x ≤ lam * M_Υ := hstep_dist
      _ ≤ (min δ_V δ_ann / (2 * (M_Υ + 1))) * M_Υ :=
          mul_le_mul_of_nonneg_right h1 hM_Υ_nn
      _ < min δ_V δ_ann := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          have : 0 < min δ_V δ_ann := lt_min hδ_V_pos hδ_ann_pos
          nlinarith
  by_cases hhalf : V x ≤ M / 2
  · have hlip_step := hV_step_lip x (show V x ≤ M + 1 by linarith) (x + lam • v)
      (hstep_lt_min.trans_le (min_le_left _ _))
    have h2 : lam ≤ M / (2 * (LV * M_Υ + 1)) := hlam_le.trans (min_le_right _ _)
    have hinc : LV * dist (x + lam • v) x ≤ M / 2 := by
      calc LV * dist (x + lam • v) x ≤ LV * (lam * M_Υ) :=
            mul_le_mul_of_nonneg_left hstep_dist hLV_nn
        _ = (LV * M_Υ) * lam := by ring
        _ ≤ (LV * M_Υ) * (M / (2 * (LV * M_Υ + 1))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ M / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith [mul_nonneg hLV_nn hM_Υ_nn]
    linarith [le_abs_self (V (x + lam • v) - V x)]
  · push Not at hhalf
    have hx_ann : x ∈ A_ann := ⟨hhalf.le, hxM⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hSA hx_ann)
    have hS : SA.Nonempty := ⟨i, hi⟩
    rw [Metric.mem_ball] at hxi
    have hδ_ann_eq : δ_ann = SA.inf' hS fun j ↦ δx j.1 j.2 / 2 := by simp [δ_ann, hS]
    have hri : δ_ann ≤ δx i.1 i.2 / 2 := hδ_ann_eq.trans_le (Finset.inf'_le _ hi)
    have hxi_ball : x ∈ Metric.ball i.1 (δx i.1 i.2) := by
      rw [Metric.mem_ball]; linarith [half_pos (hδx_pos i.1 i.2)]
    rcases eq_or_ne x (x + lam • v) with heq | hne
    · rw [← heq]; exact hxM
    · obtain ⟨y, hy_seg, z, hz_sub, hlebourg⟩ :=
        VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq (f := V) hne
          (fun w _ ↦ by
            obtain ⟨Kw, Uw, hUw, hlip_Uw⟩ := hV_lip w
            exact ⟨Kw,
              VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
                ⟨Uw, hUw, hlip_Uw⟩⟩)
      obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hy_seg
      have hy_dist_x : dist y x ≤ dist (x + lam • v) x := by
        rw [← hy_eq, dist_eq_norm, dist_eq_norm]
        have h1 : x = (a + b) • x := by rw [hab, one_smul]
        have hsub : a • x + b • (x + lam • v) - x = b • (lam • v) := by
          calc a • x + b • (x + lam • v) - x
              = a • x + b • (x + lam • v) - (a + b) • x := by congr 1
            _ = b • (lam • v) := by module
        have hnorm_step : ‖x + lam • v - x‖ = ‖lam • v‖ := by rw [add_sub_cancel_left]
        rw [hsub, hnorm_step, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
        have hb_le : b ≤ 1 := by linarith
        exact mul_le_of_le_one_left (norm_nonneg _) hb_le
      have hy_ball : y ∈ Metric.ball i.1 (δx i.1 i.2) := by
        rw [Metric.mem_ball]
        calc dist y i.1 ≤ dist y x + dist x i.1 := dist_triangle y x i.1
          _ ≤ dist (x + lam • v) x + dist x i.1 := add_le_add_left hy_dist_x _
          _ < min δ_V δ_ann + δx i.1 i.2 / 2 := add_lt_add hstep_lt_min hxi
          _ ≤ δx i.1 i.2 := by linarith [min_le_right δ_V δ_ann]
      have hinner_le : ⟪z, v⟫_ℝ ≤ -d_rate / 2 :=
        hδx i.1 i.2 x hxi_ball v hv y hy_ball z hz_sub
      have hdiff_eq : V (x + lam • v) - V x = lam * ⟪z, v⟫_ℝ := by
        rw [hlebourg, add_sub_cancel_left, inner_smul_right]
      nlinarith

/-- Piecewise-linear continuous interpolation of a discrete sequence `u : ℕ → H` with constant
stepsize `lam > 0`: on each interval `[m * lam, (m + 1) * lam]`, `piecewiseLinearEuler lam u`
interpolates linearly from `u m` to `u (m + 1)`. -/
noncomputable def piecewiseLinearEuler (lam : ℝ) (u : ℕ → H) (t : ℝ) : H :=
  let m : ℕ := Nat.floor (max 0 (t / lam))
  u m + (t - (m : ℝ) * lam) • ((1 / lam) • (u (m + 1) - u m))

private lemma piecewiseLinearEuler_natCast_mul {lam : ℝ} (hlam : 0 < lam) (u : ℕ → H) (k : ℕ) :
    piecewiseLinearEuler lam u ((k : ℝ) * lam) = u k := by
  dsimp [piecewiseLinearEuler]
  have hdiv : ((k : ℝ) * lam) / lam = (k : ℝ) := mul_div_cancel_right₀ _ hlam.ne'
  have hmax : max (0 : ℝ) (((k : ℝ) * lam) / lam) = (k : ℝ) := by
    rw [hdiv]
    exact max_eq_right (Nat.cast_nonneg k)
  rw [hmax, Nat.floor_natCast, sub_self, zero_smul, add_zero]

private lemma piecewiseLinearEuler_zero {lam : ℝ} (hlam : 0 < lam) (u : ℕ → H) :
    piecewiseLinearEuler lam u 0 = u 0 := by
  simpa using piecewiseLinearEuler_natCast_mul hlam u 0

omit [InnerProductSpace ℝ H] in
private lemma euler_step_telescope (u : ℕ → H) (m k : ℕ) :
    u (m + k) - u m = ∑ j ∈ Finset.range k, (u (m + j + 1) - u (m + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc]
    abel

private lemma piecewiseLinearEuler_sub_eq_sum {lam : ℝ} (hlam : 0 < lam) (u : ℕ → H)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let v : ℕ → H := fun m ↦ (1 / lam) • (u (m + 1) - u m)
    let m₁ : ℕ := Nat.floor (a / lam)
    let m₂ : ℕ := Nat.floor (b / lam)
    m₁ ≤ m₂ ∧
      (m₁ = m₂ →
        piecewiseLinearEuler lam u b - piecewiseLinearEuler lam u a = (b - a) • v m₁) ∧
      (m₁ < m₂ →
        piecewiseLinearEuler lam u b - piecewiseLinearEuler lam u a =
          (((m₁ + 1 : ℕ) : ℝ) * lam - a) • v m₁ +
            (∑ j ∈ Finset.range (m₂ - m₁ - 1), lam • v (m₁ + 1 + j)) +
            (b - (m₂ : ℝ) * lam) • v m₂) := by
  intro v m₁ m₂
  have hm₁_def : Nat.floor (max 0 (a / lam)) = m₁ := by
    rw [max_eq_right (div_nonneg ha hlam.le)]
  have hm₂_def : Nat.floor (max 0 (b / lam)) = m₂ := by
    rw [max_eq_right (div_nonneg (ha.trans hab) hlam.le)]
  have hm₁₂ : m₁ ≤ m₂ := Nat.floor_mono (div_le_div_of_nonneg_right hab hlam.le)
  have hstep_eq : ∀ m : ℕ, u (m + 1) - u m = lam • v m := fun m ↦ by
    dsimp [v]
    rw [one_div, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  refine ⟨hm₁₂, fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · dsimp [piecewiseLinearEuler]
    rw [hm₁_def, hm₂_def, ← heq]
    change (u m₁ + (b - (m₁ : ℝ) * lam) • v m₁) - (u m₁ + (a - (m₁ : ℝ) * lam) • v m₁) =
      (b - a) • v m₁
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1; ring
  · dsimp [piecewiseLinearEuler]
    rw [hm₁_def, hm₂_def]
    change (u m₂ + (b - (m₂ : ℝ) * lam) • v m₂) - (u m₁ + (a - (m₁ : ℝ) * lam) • v m₁) = _
    have hk_pos : 1 ≤ m₂ - m₁ := Nat.sub_pos_of_lt hlt
    have hk_succ : m₂ - m₁ = (m₂ - m₁ - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    have hm₂_eq : m₂ = m₁ + (m₂ - m₁) := (Nat.add_sub_of_le hm₁₂).symm
    have htele :
        u m₂ - u m₁ = lam • v m₁ + ∑ j ∈ Finset.range (m₂ - m₁ - 1), lam • v (m₁ + 1 + j) := by
      have h0 : u m₂ - u m₁ = ∑ j ∈ Finset.range (m₂ - m₁), (u (m₁ + j + 1) - u (m₁ + j)) := by
        simpa only [← hm₂_eq] using euler_step_telescope u m₁ (m₂ - m₁)
      rw [h0, hk_succ, Finset.sum_range_succ', add_zero, add_comm]
      simp_rw [hstep_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ac_rfl
    have h1 : (u m₂ + (b - (m₂ : ℝ) * lam) • v m₂) - (u m₁ + (a - (m₁ : ℝ) * lam) • v m₁) =
        (u m₂ - u m₁) - (a - (m₁ : ℝ) * lam) • v m₁ + (b - (m₂ : ℝ) * lam) • v m₂ := by
      abel
    rw [h1, htele]
    have hfront : lam • v m₁ - (a - (m₁ : ℝ) * lam) • v m₁ =
        (((m₁ + 1 : ℕ) : ℝ) * lam - a) • v m₁ := by
      rw [← sub_smul]
      congr 1
      push_cast
      ring
    calc lam • v m₁ + (∑ j ∈ Finset.range (m₂ - m₁ - 1), lam • v (m₁ + 1 + j)) -
            (a - (m₁ : ℝ) * lam) • v m₁ + (b - (m₂ : ℝ) * lam) • v m₂
        = (lam • v m₁ - (a - (m₁ : ℝ) * lam) • v m₁) +
            (∑ j ∈ Finset.range (m₂ - m₁ - 1), lam • v (m₁ + 1 + j)) +
            (b - (m₂ : ℝ) * lam) • v m₂ := by abel
      _ = (((m₁ + 1 : ℕ) : ℝ) * lam - a) • v m₁ +
            (∑ j ∈ Finset.range (m₂ - m₁ - 1), lam • v (m₁ + 1 + j)) +
            (b - (m₂ : ℝ) * lam) • v m₂ := by
          rw [hfront]

private lemma piecewiseLinearEuler_lipschitzOnWith_Ici {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (u : ℕ → H) (hstep : ∀ m : ℕ, ‖u (m + 1) - u m‖ ≤ lam * M) :
    LipschitzOnWith ⟨M, hM⟩ (piecewiseLinearEuler lam u) (Set.Ici 0) := by
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  change LipschitzOnWith Mnn (piecewiseLinearEuler lam u) (Set.Ici 0)
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  have hv_norm : ∀ m : ℕ, ‖(1 / lam) • (u (m + 1) - u m)‖ ≤ M := fun m ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlam), one_div_mul_eq_div,
      div_le_iff₀ hlam]
    exact (hstep m).trans_eq (mul_comm lam M)
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ‖piecewiseLinearEuler lam u b - piecewiseLinearEuler lam u a‖ ≤ M * (b - a) := by
    intro a b ha hab
    obtain ⟨hm₁₂, h_eq, h_lt⟩ := piecewiseLinearEuler_sub_eq_sum hlam u ha hab
    set m₁ : ℕ := Nat.floor (a / lam)
    set m₂ : ℕ := Nat.floor (b / lam)
    rcases hm₁₂.eq_or_lt with heq | hlt
    · rw [h_eq heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (mul_le_mul_of_nonneg_left (hv_norm m₁) (sub_nonneg.mpr hab)).trans_eq
        (mul_comm _ _)
    · rw [h_lt hlt]
      have ha_le_top : a ≤ ((m₁ + 1 : ℕ) : ℝ) * lam := by
        have hlt1 : a / lam < (m₁ : ℝ) + 1 := Nat.lt_floor_add_one (a / lam)
        rw [div_lt_iff₀ hlam] at hlt1
        push_cast
        linarith
      have hm₂_le_b : (m₂ : ℝ) * lam ≤ b := by
        have hle2 : (m₂ : ℝ) ≤ b / lam := Nat.floor_le (div_nonneg (ha.trans hab) hlam.le)
        rwa [le_div_iff₀ hlam] at hle2
      have hsum_le :
          ‖∑ j ∈ Finset.range (m₂ - m₁ - 1),
            lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j)))‖ ≤
            ((m₂ - m₁ - 1 : ℕ) : ℝ) * (lam * M) := by
        calc ‖∑ j ∈ Finset.range (m₂ - m₁ - 1),
                lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j)))‖
            ≤ ∑ j ∈ Finset.range (m₂ - m₁ - 1),
                ‖lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j)))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.range (m₂ - m₁ - 1), lam * M := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
              exact mul_le_mul_of_nonneg_left (hv_norm (m₁ + 1 + j)) hlam.le
          _ = ((m₂ - m₁ - 1 : ℕ) : ℝ) * (lam * M) := by simp
      have hk_cast : ((m₂ - m₁ - 1 : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) - 1 := by
        have h1 : 1 ≤ m₂ - m₁ := Nat.sub_pos_of_lt hlt
        rw [Nat.cast_sub h1, Nat.cast_sub hm₁₂, Nat.cast_one]
      calc ‖(((m₁ + 1 : ℕ) : ℝ) * lam - a) • ((1 / lam) • (u (m₁ + 1) - u m₁)) +
              (∑ j ∈ Finset.range (m₂ - m₁ - 1),
                lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j)))) +
              (b - (m₂ : ℝ) * lam) • ((1 / lam) • (u (m₂ + 1) - u m₂))‖
          ≤ ‖(((m₁ + 1 : ℕ) : ℝ) * lam - a) • ((1 / lam) • (u (m₁ + 1) - u m₁)) +
              (∑ j ∈ Finset.range (m₂ - m₁ - 1),
                lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j))))‖ +
              ‖(b - (m₂ : ℝ) * lam) • ((1 / lam) • (u (m₂ + 1) - u m₂))‖ :=
            norm_add_le _ _
        _ ≤ ‖(((m₁ + 1 : ℕ) : ℝ) * lam - a) • ((1 / lam) • (u (m₁ + 1) - u m₁))‖ +
              ‖∑ j ∈ Finset.range (m₂ - m₁ - 1),
                lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j)))‖ +
              ‖(b - (m₂ : ℝ) * lam) • ((1 / lam) • (u (m₂ + 1) - u m₂))‖ := by
            linarith [norm_add_le
              ((((m₁ + 1 : ℕ) : ℝ) * lam - a) • ((1 / lam) • (u (m₁ + 1) - u m₁)))
              (∑ j ∈ Finset.range (m₂ - m₁ - 1),
                lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j))))]
        _ ≤ (((m₁ + 1 : ℕ) : ℝ) * lam - a) * M + ((m₂ - m₁ - 1 : ℕ) : ℝ) * (lam * M) +
              (b - (m₂ : ℝ) * lam) * M := by
            have hfront_norm :
                ‖(((m₁ + 1 : ℕ) : ℝ) * lam - a) • ((1 / lam) • (u (m₁ + 1) - u m₁))‖ ≤
                  (((m₁ + 1 : ℕ) : ℝ) * lam - a) * M := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha_le_top)]
              exact mul_le_mul_of_nonneg_left (hv_norm m₁) (sub_nonneg.mpr ha_le_top)
            have hback_norm :
                ‖(b - (m₂ : ℝ) * lam) • ((1 / lam) • (u (m₂ + 1) - u m₂))‖ ≤
                  (b - (m₂ : ℝ) * lam) * M := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm₂_le_b)]
              exact mul_le_mul_of_nonneg_left (hv_norm m₂) (sub_nonneg.mpr hm₂_le_b)
            linarith
        _ = M * (b - a) := by
            rw [hk_cast]
            push_cast
            ring
  rw [dist_eq_norm, Real.dist_eq]
  have hMnn_coe : (Mnn : ℝ) = M := rfl
  rw [hMnn_coe]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12), norm_sub_rev]
    exact hmono t₁ t₂ ht₁ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hmono t₂ t₁ ht₂ h21

private lemma inner_piecewiseLinearEuler_sub_le {lam C : ℝ} (hlam : 0 < lam) (u : ℕ → H) (z : H)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hstep : ∀ m : ℕ, a < ((m + 1 : ℕ) : ℝ) * lam → (m : ℝ) * lam < b →
      ⟪z, (1 / lam) • (u (m + 1) - u m)⟫_ℝ ≤ C) :
    ⟪z, piecewiseLinearEuler lam u b - piecewiseLinearEuler lam u a⟫_ℝ ≤ C * (b - a) := by
  obtain ⟨hm₁₂, h_eq, h_lt⟩ := piecewiseLinearEuler_sub_eq_sum hlam u ha hab.le
  set m₁ : ℕ := Nat.floor (a / lam)
  set m₂ : ℕ := Nat.floor (b / lam)
  have ha_lt_top : a < ((m₁ + 1 : ℕ) : ℝ) * lam := by
    have hlt1 : a / lam < (m₁ : ℝ) + 1 := Nat.lt_floor_add_one (a / lam)
    rw [div_lt_iff₀ hlam] at hlt1
    push_cast
    linarith
  have hm₂_le_b : (m₂ : ℝ) * lam ≤ b := by
    have hle2 : (m₂ : ℝ) ≤ b / lam := Nat.floor_le (div_nonneg (ha.trans hab.le) hlam.le)
    rwa [le_div_iff₀ hlam] at hle2
  rcases hm₁₂.eq_or_lt with heq | hlt
  · have hm₁_lt_b : (m₁ : ℝ) * lam < b := by
      have hm₁_le_a : (m₁ : ℝ) * lam ≤ a := by
        have hle1 : (m₁ : ℝ) ≤ a / lam := Nat.floor_le (div_nonneg ha hlam.le)
        rwa [le_div_iff₀ hlam] at hle1
      exact hm₁_le_a.trans_lt hab
    rw [h_eq heq, inner_smul_right]
    exact (mul_le_mul_of_nonneg_left (hstep m₁ ha_lt_top hm₁_lt_b) (sub_nonneg.mpr hab.le)).trans_eq
      (mul_comm _ _)
  · rw [h_lt hlt]
    have hm₁_lt_b : (m₁ : ℝ) * lam < b := by
      have hm₁_le_a : (m₁ : ℝ) * lam ≤ a := by
        have hle1 : (m₁ : ℝ) ≤ a / lam := Nat.floor_le (div_nonneg ha hlam.le)
        rwa [le_div_iff₀ hlam] at hle1
      exact hm₁_le_a.trans_lt hab
    have ha_lt_m₂_top : a < ((m₂ + 1 : ℕ) : ℝ) * lam := by
      have h1 : ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm₁₂
      exact ha_lt_top.trans_le (mul_le_mul_of_nonneg_right h1 hlam.le)
    have hfront :
        ⟪z, (((m₁ + 1 : ℕ) : ℝ) * lam - a) • ((1 / lam) • (u (m₁ + 1) - u m₁))⟫_ℝ ≤
          (((m₁ + 1 : ℕ) : ℝ) * lam - a) * C := by
      rw [inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hstep m₁ ha_lt_top hm₁_lt_b) (sub_nonneg.mpr ha_lt_top.le)
    have hmid :
        ⟪z, ∑ j ∈ Finset.range (m₂ - m₁ - 1),
          lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j)))⟫_ℝ ≤
          ((m₂ - m₁ - 1 : ℕ) : ℝ) * (lam * C) := by
      rw [inner_sum]
      calc ∑ j ∈ Finset.range (m₂ - m₁ - 1),
              ⟪z, lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j)))⟫_ℝ
          ≤ ∑ _ ∈ Finset.range (m₂ - m₁ - 1), lam * C := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [inner_smul_right]
            refine mul_le_mul_of_nonneg_left (hstep (m₁ + 1 + j) ?_ ?_) hlam.le
            · have h1 : ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₁ + 1 + j + 1 : ℕ) : ℝ) := by
                exact_mod_cast by omega
              exact ha_lt_top.trans_le (mul_le_mul_of_nonneg_right h1 hlam.le)
            · have h2 : ((m₁ + 1 + j : ℕ) : ℝ) < (m₂ : ℝ) := by
                exact_mod_cast by omega
              exact (mul_lt_mul_of_pos_right h2 hlam).trans_le hm₂_le_b
        _ = ((m₂ - m₁ - 1 : ℕ) : ℝ) * (lam * C) := by simp
    have hback :
        ⟪z, (b - (m₂ : ℝ) * lam) • ((1 / lam) • (u (m₂ + 1) - u m₂))⟫_ℝ ≤
          (b - (m₂ : ℝ) * lam) * C := by
      rw [inner_smul_right]
      by_cases hb_eq : b = (m₂ : ℝ) * lam
      · simp [hb_eq]
      · have hm₂_lt_b : (m₂ : ℝ) * lam < b := lt_of_le_of_ne hm₂_le_b (Ne.symm hb_eq)
        exact mul_le_mul_of_nonneg_left (hstep m₂ ha_lt_m₂_top hm₂_lt_b) (sub_nonneg.mpr hm₂_le_b)
    have hk_cast : ((m₂ - m₁ - 1 : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) - 1 := by
      have h1 : 1 ≤ m₂ - m₁ := Nat.sub_pos_of_lt hlt
      rw [Nat.cast_sub h1, Nat.cast_sub hm₁₂, Nat.cast_one]
    rw [inner_add_right, inner_add_right]
    calc ⟪z, (((m₁ + 1 : ℕ) : ℝ) * lam - a) • ((1 / lam) • (u (m₁ + 1) - u m₁))⟫_ℝ +
            ⟪z, ∑ j ∈ Finset.range (m₂ - m₁ - 1),
              lam • ((1 / lam) • (u (m₁ + 1 + j + 1) - u (m₁ + 1 + j)))⟫_ℝ +
            ⟪z, (b - (m₂ : ℝ) * lam) • ((1 / lam) • (u (m₂ + 1) - u m₂))⟫_ℝ
        ≤ (((m₁ + 1 : ℕ) : ℝ) * lam - a) * C + ((m₂ - m₁ - 1 : ℕ) : ℝ) * (lam * C) +
            (b - (m₂ : ℝ) * lam) * C := by linarith
      _ = C * (b - a) := by
          rw [hk_cast]
          push_cast
          ring

/-- Any uniform limit on `[0, T]` (`T > 0`) of forward-Euler piecewise-linear interpolants
starting at `u₀` and remaining in a compact set `K` with vanishing stepsize `lam_k → 0` is a
differential inclusion solution `ODE.IsDiffInclusionSolOn (fun x ↦ -Υ x) T γ` with `γ 0 = u₀`. -/
private lemma isDiffInclusionSolOn_limit_of_euler [FiniteDimensional ℝ H] {Υ : H → Set H}
    {K : Set H} {u₀ : H} {T : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (hK : IsCompact K) (hT : 0 < T)
    {lam_k : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam_k k)
    (hlam_lim : Tendsto lam_k atTop (𝓝 0))
    {u_k : ℕ → ℕ → H} (heuler : ∀ k, IsDiffInclusionEulerSeq Υ (lam_k k) u₀ (u_k k))
    (hinK : ∀ k n, u_k k n ∈ K)
    {γ : ℝ → H}
    (hunif : TendstoUniformlyOn (fun k t ↦ piecewiseLinearEuler (lam_k k) (u_k k) t) γ atTop
      (Set.Icc 0 T)) :
    γ 0 = u₀ ∧ ODE.IsDiffInclusionSolOn (fun x ↦ -Υ x) T γ := by
  obtain ⟨M_Υ, hM_Υ_nn, hM_Υ⟩ := hΥ.2.2.2.exists_bound_on_isCompact hK
  have hstep_norm : ∀ k m, ‖u_k k (m + 1) - u_k k m‖ ≤ lam_k k * M_Υ := fun k m ↦ by
    obtain ⟨v, hv, heq⟩ := (heuler k).2 m
    rw [heq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hlam_pos k)]
    exact mul_le_mul_of_nonneg_left (hM_Υ _ (hinK k m) v hv) (hlam_pos k).le
  have hγk_lip : ∀ k, LipschitzOnWith ⟨M_Υ, hM_Υ_nn⟩ (piecewiseLinearEuler (lam_k k) (u_k k))
      (Set.Ici 0) := fun k ↦
    piecewiseLinearEuler_lipschitzOnWith_Ici (hlam_pos k) hM_Υ_nn (u_k k) (hstep_norm k)
  have hγ_lip : LipschitzOnWith ⟨M_Υ, hM_Υ_nn⟩ γ (Set.Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hp1 : Tendsto (fun k ↦ piecewiseLinearEuler (lam_k k) (u_k k) t₁) atTop (𝓝 (γ t₁)) :=
      hunif.tendsto_at ht₁
    have hp2 : Tendsto (fun k ↦ piecewiseLinearEuler (lam_k k) (u_k k) t₂) atTop (𝓝 (γ t₂)) :=
      hunif.tendsto_at ht₂
    exact le_of_tendsto_of_tendsto' (hp1.dist hp2) tendsto_const_nhds fun k ↦
      (hγk_lip k).dist_le_mul t₁ ht₁.1 t₂ ht₂.1
  have hγ0 : γ 0 = u₀ := by
    have hp0 : Tendsto (fun k ↦ piecewiseLinearEuler (lam_k k) (u_k k) 0) atTop (𝓝 (γ 0)) :=
      hunif.tendsto_at ⟨le_rfl, hT.le⟩
    have hconst : (fun k ↦ piecewiseLinearEuler (lam_k k) (u_k k) 0) = fun _ ↦ u₀ := by
      ext k
      rw [piecewiseLinearEuler_zero (hlam_pos k), (heuler k).1]
    rw [hconst] at hp0
    exact tendsto_nhds_unique hp0 tendsto_const_nhds
  have hγ_ac : _root_.AbsolutelyContinuousOnInterval γ 0 T := by
    have h_uIcc : LipschitzOnWith ⟨M_Υ, hM_Υ_nn⟩ γ (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
    exact h_uIcc.absolutelyContinuousOnInterval
  obtain ⟨v_ac, hv_int, hrep, hae_v⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT.le hγ_lip
  have hae_deriv : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt γ (v_ac t) t := by
    filter_upwards [hae_v] with t ht
    exact ht.1
  have hae_ne0 : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton]] with t ht _
    exact ht
  have hae_neT : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ≠ T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t ht _
    exact ht
  have hae_in_Υ : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), -v_ac t ∈ (fun x ↦ -Υ x) (γ t) := by
    filter_upwards [hae_deriv, ae_restrict_mem measurableSet_Icc, hae_ne0, hae_neT]
      with t₀ hdt₀ ht₀_mem ht₀_0 ht₀_T
    rw [Set.mem_neg, neg_neg]
    by_contra hnot_mem
    set w₀ : H := v_ac t₀
    have hne_Υ : (Υ (γ t₀)).Nonempty := hΥ.1 (γ t₀)
    have hcomp_Υ : IsComplete (Υ (γ t₀)) := (hΥ.isCompact_apply (γ t₀)).isComplete
    have hconv_Υ : Convex ℝ (Υ (γ t₀)) := hΥ.2.1 (γ t₀)
    set p₀ : H := GameTheory.hilbertProjection (Υ (γ t₀)) hne_Υ hcomp_Υ hconv_Υ w₀
    have hp₀_mem : p₀ ∈ Υ (γ t₀) :=
      GameTheory.hilbertProjection_mem (Υ (γ t₀)) hne_Υ hcomp_Υ hconv_Υ w₀
    have hw_ne_p : w₀ ≠ p₀ := fun heq ↦ hnot_mem (heq ▸ hp₀_mem)
    set z : H := w₀ - p₀
    set δ : ℝ := ‖z‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne_p)
    have hproj_le : ∀ y ∈ Υ (γ t₀), ⟪z, y⟫_ℝ ≤ ⟪z, w₀⟫_ℝ - δ ^ 2 := fun y hy ↦ by
      have h1 : ⟪z, y - p₀⟫_ℝ ≤ 0 :=
        GameTheory.inner_hilbertProjection_le_zero hne_Υ hcomp_Υ hconv_Υ w₀ hy
      have h2 : ⟪z, y⟫_ℝ ≤ ⟪z, p₀⟫_ℝ := by
        rw [inner_sub_right] at h1
        linarith
      have h3 : ⟪z, w₀⟫_ℝ - ⟪z, p₀⟫_ℝ = δ ^ 2 := by
        rw [← inner_sub_right]
        exact real_inner_self_eq_norm_sq z
      linarith
    set rad : ℝ := δ ^ 2 / (2 * (δ + 1))
    have hrad_pos : 0 < rad := by positivity
    obtain ⟨η, hη_pos, hη⟩ := hΥ.exists_delta_subset_thickening (γ t₀) hrad_pos
    have hthick_le : ∀ x : H, dist x (γ t₀) < η → ∀ v ∈ Υ x,
        ⟪z, v⟫_ℝ ≤ ⟪z, w₀⟫_ℝ - δ ^ 2 / 2 := fun x hx v hv ↦ by
      have hv_th := hη x hx hv
      obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_thickening_iff.mp hv_th
      rw [dist_eq_norm] at hy_dist
      have h1 : ⟪z, y⟫_ℝ ≤ ⟪z, w₀⟫_ℝ - δ ^ 2 := hproj_le y hy_mem
      have h2 : ⟪z, v - y⟫_ℝ ≤ δ * rad := by
        calc ⟪z, v - y⟫_ℝ ≤ ‖z‖ * ‖v - y‖ := real_inner_le_norm _ _
          _ ≤ δ * rad := mul_le_mul_of_nonneg_left hy_dist.le hδ_pos.le
      have h3 : δ * rad ≤ δ ^ 2 / 2 := by
        dsimp [rad]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith
      rw [inner_sub_right] at h2
      linarith
    have hslope_lim : Tendsto (fun h : ℝ ↦ ⟪z, (1 / h) • (γ (t₀ + h) - γ t₀)⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪z, w₀⟫_ℝ) := by
      have ht_add : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] (0 : ℝ)) (𝓝 t₀) := by
        have h := (tendsto_const_nhds (x := t₀)).add
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0))
        rwa [add_zero] at h
      have h0_add : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] (0 : ℝ)) (𝓝[≠] t₀) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨ht_add,
          eventually_of_mem self_mem_nhdsWithin fun _ hh ↦ ne_of_gt (lt_add_of_pos_right t₀ hh)⟩
      have h1 : Tendsto (fun h : ℝ ↦ (1 / h) • (γ (t₀ + h) - γ t₀)) (𝓝[>] (0 : ℝ)) (𝓝 w₀) :=
        ((hasDerivAt_iff_tendsto_slope.mp hdt₀).comp h0_add).congr fun h ↦ by
          simp [slope, vsub_eq_sub, add_sub_cancel_left]
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp h1
    have ht₀_pos : 0 < t₀ := ht₀_mem.1.lt_of_ne' ht₀_0
    have ht₀_lt : t₀ < T := ht₀_mem.2.lt_of_ne ht₀_T
    have hev_h1 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ⟪z, w₀⟫_ℝ - δ ^ 2 / 4 <
        ⟪z, (1 / h) • (γ (t₀ + h) - γ t₀)⟫_ℝ :=
      hslope_lim (Ioi_mem_nhds (by linarith [sq_pos_of_pos hδ_pos]))
    have hev_h2 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < min (T - t₀) (η / (3 * (M_Υ + 1))) := by
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff]
      refine ⟨Set.Iio (min (T - t₀) (η / (3 * (M_Υ + 1)))), fun _ hx _ ↦ hx, isOpen_Iio, ?_⟩
      rw [Set.mem_Iio]
      exact lt_min (sub_pos.mpr ht₀_lt) (by positivity)
    have hev_pos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < h := self_mem_nhdsWithin
    obtain ⟨h, hh_pos, hh_inner, hh_small⟩ := (hev_pos.and (hev_h1.and hev_h2)).exists
    have hth_le_T : t₀ + h ≤ T := by linarith [hh_small.trans_le (min_le_left _ _)]
    have hev_unif : ∀ᶠ k in atTop, ∀ s ∈ Set.Icc 0 T,
        dist (piecewiseLinearEuler (lam_k k) (u_k k) s) (γ s) < η / 3 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (η / 3) (by positivity)] with k hk s hs
      rw [dist_comm]
      exact hk s hs
    have hev_lam : ∀ᶠ k in atTop, lam_k k < η / (3 * (M_Υ + 1)) :=
      hlam_lim (Iio_mem_nhds (by positivity))
    have hev_bound : ∀ᶠ k in atTop,
        ⟪z, piecewiseLinearEuler (lam_k k) (u_k k) (t₀ + h) -
          piecewiseLinearEuler (lam_k k) (u_k k) t₀⟫_ℝ ≤ (⟪z, w₀⟫_ℝ - δ ^ 2 / 2) * h := by
      filter_upwards [hev_unif, hev_lam] with k hk_unif hk_lam
      have hM_plus_pos : 0 < M_Υ + 1 := by linarith
      have hstep_inner : ∀ m : ℕ, t₀ < ((m + 1 : ℕ) : ℝ) * lam_k k →
          (m : ℝ) * lam_k k < t₀ + h →
          ⟪z, (1 / lam_k k) • (u_k k (m + 1) - u_k k m)⟫_ℝ ≤ ⟪z, w₀⟫_ℝ - δ ^ 2 / 2 := by
        intro m hm_hi hm_lo
        obtain ⟨v, hv_mem, hv_eq⟩ := (heuler k).2 m
        have hvel_eq : (1 / lam_k k) • (u_k k (m + 1) - u_k k m) = v := by
          rw [hv_eq, add_sub_cancel_left, one_div, smul_smul, inv_mul_cancel₀ (hlam_pos k).ne',
            one_smul]
        rw [hvel_eq]
        refine hthick_le (u_k k m) ?_ v hv_mem
        set s_star : ℝ := max t₀ ((m : ℝ) * lam_k k)
        have hs_ge_t₀ : t₀ ≤ s_star := le_max_left _ _
        have hs_le_th : s_star ≤ t₀ + h := max_le (by linarith) hm_lo.le
        have hs_mem : s_star ∈ Set.Icc 0 T := ⟨ht₀_pos.le.trans hs_ge_t₀, hs_le_th.trans hth_le_T⟩
        have hs_ge_m : (m : ℝ) * lam_k k ≤ s_star := le_max_right _ _
        have hs_lt_m1 : s_star < ((m + 1 : ℕ) : ℝ) * lam_k k :=
          max_lt hm_hi (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) (hlam_pos k))
        have hm_floor : Nat.floor (max 0 (s_star / lam_k k)) = m := by
          rw [max_eq_right (div_nonneg hs_mem.1 (hlam_pos k).le), Nat.floor_eq_iff
            (div_nonneg hs_mem.1 (hlam_pos k).le)]
          refine ⟨(le_div_iff₀ (hlam_pos k)).mpr hs_ge_m, ?_⟩
          rw [div_lt_iff₀ (hlam_pos k)]
          push_cast at hs_lt_m1
          exact hs_lt_m1
        have hγk_s : piecewiseLinearEuler (lam_k k) (u_k k) s_star =
            u_k k m + (s_star - (m : ℝ) * lam_k k) • v := by
          dsimp [piecewiseLinearEuler]
          rw [hm_floor, hvel_eq]
        have hd1 : dist (u_k k m) (piecewiseLinearEuler (lam_k k) (u_k k) s_star) < η / 3 := by
          rw [hγk_s, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hs_ge_m)]
          have hs_diff_le : s_star - (m : ℝ) * lam_k k ≤ lam_k k := by
            push_cast at hs_lt_m1
            linarith
          calc (s_star - (m : ℝ) * lam_k k) * ‖v‖ ≤ lam_k k * M_Υ :=
                mul_le_mul hs_diff_le (hM_Υ _ (hinK k m) v hv_mem) (norm_nonneg _) (hlam_pos k).le
            _ ≤ (η / (3 * (M_Υ + 1))) * M_Υ :=
                mul_le_mul_of_nonneg_right hk_lam.le hM_Υ_nn
            _ < η / 3 := by
                rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_three]
                nlinarith
        have hd2 : dist (piecewiseLinearEuler (lam_k k) (u_k k) s_star) (γ s_star) < η / 3 :=
          hk_unif s_star hs_mem
        have hd3 : dist (γ s_star) (γ t₀) < η / 3 := by
          calc dist (γ s_star) (γ t₀) ≤ (M_Υ : ℝ) * dist s_star t₀ :=
                hγ_lip.dist_le_mul s_star hs_mem t₀ ht₀_mem
            _ = M_Υ * (s_star - t₀) := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge_t₀)]
            _ ≤ M_Υ * h := mul_le_mul_of_nonneg_left (by linarith) hM_Υ_nn
            _ ≤ M_Υ * (η / (3 * (M_Υ + 1))) :=
                mul_le_mul_of_nonneg_left (hh_small.trans_le (min_le_right _ _)).le hM_Υ_nn
            _ < η / 3 := by
                rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_three]
                nlinarith
        calc dist (u_k k m) (γ t₀)
            ≤ dist (u_k k m) (piecewiseLinearEuler (lam_k k) (u_k k) s_star) +
                dist (piecewiseLinearEuler (lam_k k) (u_k k) s_star) (γ s_star) +
                dist (γ s_star) (γ t₀) :=
              (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
          _ < η / 3 + η / 3 + η / 3 := by linarith
          _ = η := by ring
      have h1 := inner_piecewiseLinearEuler_sub_le (hlam_pos k) (u_k k) z ht₀_pos.le
        (by linarith) hstep_inner
      simpa [add_sub_cancel_left] using h1
    have hlim_sub : Tendsto (fun k ↦ ⟪z, piecewiseLinearEuler (lam_k k) (u_k k) (t₀ + h) -
        piecewiseLinearEuler (lam_k k) (u_k k) t₀⟫_ℝ) atTop (𝓝 ⟪z, γ (t₀ + h) - γ t₀⟫_ℝ) := by
      have hp1 : Tendsto (fun k ↦ piecewiseLinearEuler (lam_k k) (u_k k) (t₀ + h)) atTop
          (𝓝 (γ (t₀ + h))) := hunif.tendsto_at ⟨by linarith, hth_le_T⟩
      have hp2 : Tendsto (fun k ↦ piecewiseLinearEuler (lam_k k) (u_k k) t₀) atTop
          (𝓝 (γ t₀)) := hunif.tendsto_at ht₀_mem
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp (hp1.sub hp2)
    have hγ_th_le : ⟪z, γ (t₀ + h) - γ t₀⟫_ℝ ≤ (⟪z, w₀⟫_ℝ - δ ^ 2 / 2) * h :=
      le_of_tendsto hlim_sub hev_bound
    have hquot_le : ⟪z, (1 / h) • (γ (t₀ + h) - γ t₀)⟫_ℝ ≤ ⟪z, w₀⟫_ℝ - δ ^ 2 / 2 := by
      rw [inner_smul_right, one_div, inv_mul_le_iff₀ hh_pos, mul_comm]
      exact hγ_th_le
    linarith [sq_pos_of_pos hδ_pos]
  exact ⟨hγ0, ⟨v_ac, hv_int, hrep, hae_in_Υ⟩⟩

end EulerCompactnessAndInvariance

/-! ### 3. Consistent Discretization of Differential Inclusions (Theorem 5.2, `\label{tr4}`) -/

section Theorem52

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Theorem 5.2 (`\label{tr4}`, lines 722–739 of `main.tex`, citing Garg et al. 2021)**:
under the hypotheses of Theorem 5.1 on a finite-dimensional real Hilbert space `H` together with the
quadratic lower growth condition `V(u) ≥ c ‖u - ū‖²` (`c > 0`), for every initial state `u₀` and
every tolerance `ε > 0`, there exists a threshold stepsize `λ* > 0` such that for all `λ ∈ (0, λ*]`
and every forward-Euler sequence `u_{n+1} ∈ u_n + λ Υ(u_n)` starting at `u₀`,
`‖u_n - ū‖ < gargDiscretizationBound c s₁ s₂ ν λ ε n` for all `n ≥ 1`. -/
theorem garg_diffInclusion_euler_consistent [FiniteDimensional ℝ H] {Υ : H → Set H} {uBar : H}
    {V : H → ℝ} {s₁ s₂ ν c : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν) (hc : 0 < c)
    (hV_zero : V uBar = 0) (hV_pos : ∀ u, u ≠ uBar → 0 < V u)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uBar + x)))
    (hV_lip : LocallyLipschitz V) (hV_reg : IsClarkeRegular V)
    (hV_diss : IsStrongSetValuedLyapunovDissipation Υ V uBar s₁ s₂ ν)
    (hquad : ∀ u : H, c * ‖u - uBar‖ ^ 2 ≤ V u)
    (u₀ : H) {eps : ℝ} (heps : 0 < eps) :
    ∃ lamStar > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lamStar →
      ∀ u : ℕ → H, IsDiffInclusionEulerSeq Υ lam u₀ u →
        ∀ n : ℕ, 1 ≤ n → ‖u n - uBar‖ < gargDiscretizationBound c s₁ s₂ ν lam eps n := by
  have hV_cont : Continuous V := hV_lip.continuous
  let M : ℝ := max (V u₀) 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let K_sub : Set H := {x : H | V x ≤ M}
  have hK_sub : IsCompact K_sub := isCompact_sublevel_of_radiallyUnbounded hV_cont hV_rad M
  obtain ⟨lam_M, hlam_M_pos, hinv_M⟩ := sublevel_forward_invariant hΥ hs₁ hs₂ hν hM_pos
    hV_zero hV_rad hV_lip hV_diss
  let r_eps : ℝ := c * (eps / 2) ^ 2
  have hr_eps_pos : 0 < r_eps := by positivity
  obtain ⟨lam_eps, hlam_eps_pos, hinv_eps⟩ := sublevel_forward_invariant hΥ hs₁ hs₂ hν hr_eps_pos
    hV_zero hV_rad hV_lip hV_diss
  have hr_eps_norm : ∀ x : H, V x ≤ r_eps → ‖x - uBar‖ < eps := fun x hx ↦ by
    have h1 : ‖x - uBar‖ ^ 2 ≤ (eps / 2) ^ 2 := by
      have h2 := (hquad x).trans hx
      dsimp [r_eps] at h2
      nlinarith
    have h2 : ‖x - uBar‖ ≤ eps / 2 := by
      nlinarith [norm_nonneg (x - uBar)]
    linarith
  obtain ⟨δ_near, hδ_near_pos, hnear⟩ := Metric.mem_nhds_iff.mp
    (hV_cont.continuousAt.preimage_mem_nhds
      (Iic_mem_nhds (by rw [hV_zero]; exact hr_eps_pos) : Set.Iic r_eps ∈ 𝓝 (V uBar)))
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  have hsq_pos : 0 < Real.sqrt (s₁ * s₂) := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
  let Tmax : ℝ := Real.pi * ν / (2 * Real.sqrt (s₁ * s₂))
  have hTmax_pos : 0 < Tmax := div_pos (mul_pos Real.pi_pos hν_pos) (mul_pos zero_lt_two hsq_pos)
  let T : ℝ := Tmax + 1
  have hT_pos : 0 < T := by linarith
  by_contra hno
  push Not at hno
  have hseq : ∀ k : ℕ, ∃ lam : ℝ, 0 < lam ∧ lam ≤ min lam_M (min lam_eps (1 / ((k : ℝ) + 1))) ∧
      ∃ u : ℕ → H, IsDiffInclusionEulerSeq Υ lam u₀ u ∧
        ∃ n : ℕ, 1 ≤ n ∧ gargDiscretizationBound c s₁ s₂ ν lam eps n ≤ ‖u n - uBar‖ := by
    intro k
    obtain ⟨lam, hlam_pos, hlam_le, u, heu, n, hn1, hbad⟩ :=
      hno (min lam_M (min lam_eps (1 / ((k : ℝ) + 1))))
        (lt_min hlam_M_pos (lt_min hlam_eps_pos (by positivity)))
    exact ⟨lam, hlam_pos, hlam_le, u, heu, n, hn1, hbad⟩
  choose lam_k hlam_k_pos hlam_k_le u_k heuler_k n_k hn_k_ge hbad_k using hseq
  have hlam_k_lim : Tendsto lam_k atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hlam_k_pos k).le)
      (fun k ↦ (hlam_k_le k).trans ((min_le_right _ _).trans (min_le_right _ _))) ?_
    have h_one_div : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div] using h_one_div
  have hinK : ∀ k n, u_k k n ∈ K_sub := by
    intro k n
    induction n with
    | zero =>
      change V (u_k k 0) ≤ M
      rw [(heuler_k k).1]
      exact le_max_left _ _
    | succ n ih =>
      obtain ⟨v, hv, heq⟩ := (heuler_k k).2 n
      change V (u_k k (n + 1)) ≤ M
      rw [heq]
      exact hinv_M (lam_k k) (hlam_k_pos k) ((hlam_k_le k).trans (min_le_left _ _))
        (u_k k n) ih v hv
  obtain ⟨M_Υ, hM_Υ_nn, hM_Υ⟩ := hΥ.2.2.2.exists_bound_on_isCompact hK_sub
  have hstep_norm : ∀ k m, ‖u_k k (m + 1) - u_k k m‖ ≤ lam_k k * M_Υ := fun k m ↦ by
    obtain ⟨v, hv, heq⟩ := (heuler_k k).2 m
    rw [heq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hlam_k_pos k)]
    exact mul_le_mul_of_nonneg_left (hM_Υ _ (hinK k m) v hv) (hlam_k_pos k).le
  have hγk_lip : ∀ k, LipschitzOnWith ⟨M_Υ, hM_Υ_nn⟩ (piecewiseLinearEuler (lam_k k) (u_k k))
      (Set.Ici 0) := fun k ↦
    piecewiseLinearEuler_lipschitzOnWith_Ici (hlam_k_pos k) hM_Υ_nn (u_k k) (hstep_norm k)
  let I : Type _ := Set.Icc (0 : ℝ) T
  have hI_compact : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let fk : ℕ → I →ᵇ H := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I ↦ piecewiseLinearEuler (lam_k k) (u_k k) t.1,
        (hγk_lip k).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2.1⟩
  let K_box : Set H := Metric.closedBall u₀ (T * M_Υ)
  have hfk_in_box : ∀ g ∈ Set.range fk, ∀ t : I, g t ∈ K_box := by
    rintro _ ⟨k, rfl⟩ t
    rw [Metric.mem_closedBall]
    have h0 : piecewiseLinearEuler (lam_k k) (u_k k) 0 = u₀ := by
      rw [piecewiseLinearEuler_zero (hlam_k_pos k), (heuler_k k).1]
    calc dist (fk k t) u₀
        = dist (piecewiseLinearEuler (lam_k k) (u_k k) t.1)
            (piecewiseLinearEuler (lam_k k) (u_k k) 0) := by
          dsimp [fk]; rw [h0]
      _ ≤ (M_Υ : ℝ) * dist t.1 (0 : ℝ) := (hγk_lip k).dist_le_mul t.1 t.2.1 0 le_rfl
      _ = M_Υ * t.1 := by rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      _ ≤ M_Υ * T := mul_le_mul_of_nonneg_left t.2.2 hM_Υ_nn
      _ = T * M_Υ := mul_comm _ _
  have hfk_equi : Equicontinuous (fun i : Set.range fk ↦ (i.1 : I → H)) := by
    have hM_plus_pos : 0 < M_Υ + 1 := by linarith
    rw [Equicontinuous]
    intro t
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    refine ⟨Metric.ball t (ε / (2 * (M_Υ + 1))),
      Metric.ball_mem_nhds t (by positivity),
      fun s₁ hs₁ s₂ hs₂ ⟨_, k, rfl⟩ ↦ ?_⟩
    rw [Metric.mem_ball] at hs₁ hs₂
    have hdist_s : dist s₁.1 s₂.1 < ε / (M_Υ + 1) := by
      calc dist s₁.1 s₂.1 ≤ dist s₁.1 t.1 + dist t.1 s₂.1 := dist_triangle _ _ _
        _ < ε / (2 * (M_Υ + 1)) + ε / (2 * (M_Υ + 1)) :=
            add_lt_add hs₁ (by rwa [dist_comm])
        _ = ε / (M_Υ + 1) := by field_simp; ring
    calc dist (fk k s₁) (fk k s₂)
        ≤ (M_Υ : ℝ) * dist s₁.1 s₂.1 := (hγk_lip k).dist_le_mul s₁.1 s₁.2.1 s₂.1 s₂.2.1
      _ ≤ M_Υ * (ε / (M_Υ + 1)) := mul_le_mul_of_nonneg_left hdist_s.le hM_Υ_nn
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hM_plus_pos]
          nlinarith
  have hcomp_range : IsCompact (closure (Set.range fk)) :=
    BoundedContinuousFunction.arzela_ascoli K_box (isCompact_closedBall u₀ (T * M_Υ))
      (Set.range fk) (fun g t hg ↦ hfk_in_box g hg t) hfk_equi
  obtain ⟨flim, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_range.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  let γ : ℝ → H := fun t ↦
    flim ⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT_pos.le (min_le_right _ _)⟩⟩
  have hunif : TendstoUniformlyOn
      (fun j t ↦ piecewiseLinearEuler (lam_k (φ j)) (u_k (φ j)) t) γ atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hφ_lim δ hδ
    refine Filter.eventually_atTop.mpr ⟨J, fun j hj t ht ↦ ?_⟩
    have hm : max 0 (min t T) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
    have h1 : dist (fk (φ j) ⟨t, ht⟩) (flim ⟨t, ht⟩) ≤ dist (fk (φ j)) flim :=
      BoundedContinuousFunction.dist_coe_le_dist (f := fk (φ j)) (g := flim) ⟨t, ht⟩
    have h2 : γ t = flim ⟨t, ht⟩ := by
      dsimp [γ]
      congr 1
      ext
      exact hm
    rw [h2, dist_comm]
    exact h1.trans_lt (hJ j hj)
  obtain ⟨hγ0, hγ_sol⟩ := isDiffInclusionSolOn_limit_of_euler hΥ hK_sub hT_pos
    (fun j ↦ hlam_k_pos (φ j)) (hlam_k_lim.comp hφ_mono.tendsto_atTop)
    (fun j ↦ heuler_k (φ j)) (fun j n ↦ hinK (φ j) n) hunif
  have hγ_trig := garg_diffInclusion_lyapunov_trig_bound_on hΥ hs₁ hs₂ hν hT_pos
    hV_zero hV_pos hV_lip hV_reg
    (fun u hu w hw ↦ hV_diss.mem_diffInclusionLieDerivSet_le hV_lip hu hw) hγ_sol
  have hγ_err : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖γ t - uBar‖ ≤
        if t < Tmax then
          (1 / Real.sqrt c) *
            (Real.sqrt (s₁ / s₂) *
              Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t)) ^ (ν / 2)
        else 0 := by
    intro t ht0 htT
    split_ifs with ht_lt
    · have hVt := hγ_trig.1 t ht0 htT ht_lt
      have hsq : ‖γ t - uBar‖ ^ 2 ≤
          ((1 / Real.sqrt c) *
            (Real.sqrt (s₁ / s₂) *
              Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t)) ^ (ν / 2)) ^ 2 := by
        have hc_sq : (1 / Real.sqrt c) ^ 2 = c⁻¹ := by
          rw [one_div, inv_pow, Real.sq_sqrt hc.le]
        have hrpow_sq :
            ((Real.sqrt (s₁ / s₂) *
                Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t)) ^ (ν / 2)) ^ 2 =
              (Real.sqrt (s₁ / s₂) *
                Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t)) ^ ν := by
          rw [← Real.rpow_two, ← Real.rpow_mul (by
            have harg_pos : 0 < Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t := by
              dsimp [Tmax] at ht_lt
              rw [lt_div_iff₀ (mul_pos zero_lt_two hsq_pos)] at ht_lt
              have h1 : (Real.sqrt (s₁ * s₂) / ν) * t < Real.pi / 2 := by
                rw [div_mul_eq_mul_div, div_lt_div_iff₀ hν_pos zero_lt_two]
                linarith
              linarith
            have harg_le : Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t ≤ Real.pi / 2 := by
              nlinarith [div_pos hsq_pos hν_pos]
            exact mul_nonneg (Real.sqrt_nonneg _)
              (Real.tan_nonneg_of_nonneg_of_le_pi_div_two harg_pos.le harg_le))]
          congr 1; ring
        rw [mul_pow, hc_sq, hrpow_sq]
        have hquad_t := (hquad (γ t)).trans hVt
        calc ‖γ t - uBar‖ ^ 2 = c⁻¹ * (c * ‖γ t - uBar‖ ^ 2) := by field_simp [hc.ne']
          _ ≤ c⁻¹ * (Real.sqrt (s₁ / s₂) *
                Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t)) ^ ν :=
              mul_le_mul_of_nonneg_left hquad_t (inv_nonneg.mpr hc.le)
      have harg_pos : 0 < Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t := by
        dsimp [Tmax] at ht_lt
        rw [lt_div_iff₀ (mul_pos zero_lt_two hsq_pos)] at ht_lt
        have h1 : (Real.sqrt (s₁ * s₂) / ν) * t < Real.pi / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hν_pos zero_lt_two]
          linarith
        linarith
      have harg_le : Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t ≤ Real.pi / 2 := by
        nlinarith [div_pos hsq_pos hν_pos]
      have hrhs_nn : 0 ≤ (1 / Real.sqrt c) *
          (Real.sqrt (s₁ / s₂) *
            Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t)) ^ (ν / 2) := by
        have htan_nn := Real.tan_nonneg_of_nonneg_of_le_pi_div_two harg_pos.le harg_le
        positivity
      nlinarith [norm_nonneg (γ t - uBar)]
    · push Not at ht_lt
      rw [hγ_trig.2 t ht_lt htT, sub_self, norm_zero]
  by_cases hfreq : ∃ᶠ j in atTop, lam_k (φ j) * (n_k (φ j) : ℝ) ≤ T
  · have hev_eps : ∀ᶠ j in atTop, ∀ t ∈ Set.Icc 0 T,
        dist (piecewiseLinearEuler (lam_k (φ j)) (u_k (φ j)) t) (γ t) < eps := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif eps heps] with j hj t ht
      rw [dist_comm]
      exact hj t ht
    obtain ⟨j, hj_le, hj_eps⟩ := (hfreq.and_eventually hev_eps).exists
    set lamj : ℝ := lam_k (φ j)
    set nj : ℕ := n_k (φ j)
    set tj : ℝ := lamj * (nj : ℝ)
    have hnj_pos : 0 < (nj : ℝ) := by exact_mod_cast hn_k_ge (φ j)
    have htj_pos : 0 < tj := mul_pos (hlam_k_pos (φ j)) hnj_pos
    have htj_mem : tj ∈ Set.Icc 0 T := ⟨htj_pos.le, hj_le⟩
    have hinterp_tj : piecewiseLinearEuler lamj (u_k (φ j)) tj = u_k (φ j) nj := by
      have heq : tj = (nj : ℝ) * lamj := mul_comm _ _
      rw [heq]
      exact piecewiseLinearEuler_natCast_mul (hlam_k_pos (φ j)) (u_k (φ j)) nj
    have hd_γ : dist (u_k (φ j) nj) (γ tj) < eps := by
      rw [← hinterp_tj]
      exact hj_eps tj htj_mem
    have hbound_eq : gargDiscretizationBound c s₁ s₂ ν lamj eps nj =
        (if tj < Tmax then
          (1 / Real.sqrt c) *
            (Real.sqrt (s₁ / s₂) *
              Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * tj)) ^ (ν / 2)
        else 0) + eps := by
      rw [gargDiscretizationBound_def]
      have hcond : ((nj : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lamj)) ↔ tj < Tmax := by
        dsimp [tj, Tmax]
        rw [lt_div_iff₀ (mul_pos (mul_pos zero_lt_two hsq_pos) (hlam_k_pos (φ j))),
          lt_div_iff₀ (mul_pos zero_lt_two hsq_pos)]
        constructor <;> intro h <;> linarith
      by_cases hc_tj : tj < Tmax
      · have h1 : ((nj : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lamj)) := hcond.mpr hc_tj
        simp only [h1, hc_tj, ↓reduceIte]
        congr 5
        dsimp [tj]
        ring
      · have h1 : ¬ ((nj : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lamj)) :=
          fun h ↦ hc_tj (hcond.mp h)
        simp only [h1, hc_tj, ↓reduceIte, zero_add]
    have htri : ‖u_k (φ j) nj - uBar‖ < gargDiscretizationBound c s₁ s₂ ν lamj eps nj := by
      calc ‖u_k (φ j) nj - uBar‖
          ≤ ‖u_k (φ j) nj - γ tj‖ + ‖γ tj - uBar‖ := by
            have h := norm_sub_le (u_k (φ j) nj - γ tj) (uBar - γ tj)
            rw [norm_sub_rev uBar (γ tj)] at h
            simpa using h
        _ < eps +
              (if tj < Tmax then
                (1 / Real.sqrt c) *
                  (Real.sqrt (s₁ / s₂) *
                    Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * tj)) ^ (ν / 2)
              else 0) :=
            add_lt_add_of_lt_of_le (by rwa [← dist_eq_norm]) (hγ_err tj htj_pos hj_le)
        _ = gargDiscretizationBound c s₁ s₂ ν lamj eps nj := by linarith [hbound_eq]
    exact not_le_of_gt htri (hbad_k (φ j))
  · rw [Filter.not_frequently] at hfreq
    have hev_lam_half : ∀ᶠ j in atTop, lam_k (φ j) < 1 / 2 :=
      (hlam_k_lim.comp hφ_mono.tendsto_atTop) (Iio_mem_nhds (by norm_num))
    have hev_near : ∀ᶠ j in atTop, ∀ t ∈ Set.Icc 0 T,
        dist (piecewiseLinearEuler (lam_k (φ j)) (u_k (φ j)) t) (γ t) < δ_near := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ_near hδ_near_pos] with j hj t ht
      rw [dist_comm]
      exact hj t ht
    obtain ⟨j, hj_gt, hj_half, hj_near⟩ := (hfreq.and (hev_lam_half.and hev_near)).exists
    push Not at hj_gt
    set lamj : ℝ := lam_k (φ j)
    set nj : ℕ := n_k (φ j)
    set mj : ℕ := Nat.floor (T / lamj)
    have hmj_le_T : (mj : ℝ) * lamj ≤ T := by
      have h1 : (mj : ℝ) ≤ T / lamj := Nat.floor_le (div_nonneg hT_pos.le (hlam_k_pos (φ j)).le)
      rwa [le_div_iff₀ (hlam_k_pos (φ j))] at h1
    have hT_lt_mj1 : T < ((mj : ℝ) + 1) * lamj := by
      have h1 : T / lamj < (mj : ℝ) + 1 := Nat.lt_floor_add_one (T / lamj)
      rwa [div_lt_iff₀ (hlam_k_pos (φ j))] at h1
    have hTmax_lt_mj : Tmax < (mj : ℝ) * lamj := by
      dsimp [T] at hT_lt_mj1
      linarith
    have hmj_le_nj : mj ≤ nj := by
      have hlt_real : (mj : ℝ) < (nj : ℝ) := by
        nlinarith [hlam_k_pos (φ j)]
      exact_mod_cast hlt_real.le
    have hmj_nn : (0 : ℝ) ≤ (mj : ℝ) * lamj :=
      mul_nonneg (Nat.cast_nonneg _) (hlam_k_pos (φ j)).le
    have htm_mem : (mj : ℝ) * lamj ∈ Set.Icc 0 T := ⟨hmj_nn, hmj_le_T⟩
    have hγ_tm : γ ((mj : ℝ) * lamj) = uBar := hγ_trig.2 _ hTmax_lt_mj.le hmj_le_T
    have hinterp_tm : piecewiseLinearEuler lamj (u_k (φ j)) ((mj : ℝ) * lamj) = u_k (φ j) mj :=
      piecewiseLinearEuler_natCast_mul (hlam_k_pos (φ j)) (u_k (φ j)) mj
    have hdist_uBar : dist (u_k (φ j) mj) uBar < δ_near := by
      rw [← hinterp_tm, ← hγ_tm]
      exact hj_near ((mj : ℝ) * lamj) htm_mem
    have hV_mj : V (u_k (φ j) mj) ≤ r_eps := hnear hdist_uBar
    have hV_tail : ∀ d : ℕ, V (u_k (φ j) (mj + d)) ≤ r_eps := by
      intro d
      induction d with
      | zero => simpa using hV_mj
      | succ d ih =>
        obtain ⟨v, hv, heq⟩ := (heuler_k (φ j)).2 (mj + d)
        rw [Nat.add_succ, heq]
        exact hinv_eps lamj (hlam_k_pos (φ j))
          ((hlam_k_le (φ j)).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (u_k (φ j) (mj + d)) ih v hv
    have hV_nj : V (u_k (φ j) nj) ≤ r_eps := by
      have hnj_eq : nj = mj + (nj - mj) := (Nat.add_sub_of_le hmj_le_nj).symm
      rw [hnj_eq]
      exact hV_tail (nj - mj)
    have hnorm_nj : ‖u_k (φ j) nj - uBar‖ < eps := hr_eps_norm _ hV_nj
    have hnj_ge_hor : Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lamj) ≤ (nj : ℝ) := by
      rw [div_le_iff₀ (mul_pos (mul_pos zero_lt_two hsq_pos) (hlam_k_pos (φ j)))]
      have hTmax_le_nj : Tmax ≤ (nj : ℝ) * lamj := by
        have hmj_le_nj_real : (mj : ℝ) ≤ (nj : ℝ) := by exact_mod_cast hmj_le_nj
        nlinarith [hlam_k_pos (φ j)]
      dsimp [Tmax] at hTmax_le_nj
      rw [div_le_iff₀ (mul_pos zero_lt_two hsq_pos)] at hTmax_le_nj
      linarith
    have hlt_bound : ‖u_k (φ j) nj - uBar‖ < gargDiscretizationBound c s₁ s₂ ν lamj eps nj := by
      rwa [gargDiscretizationBound_of_ge hnj_ge_hor]
    exact not_le_of_gt hlt_bound (hbad_k (φ j))

end Theorem52

end Papers.arxiv_2503_04590
