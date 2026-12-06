module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Global
   Finite-time and Global Fixed-time stable Dynamical Systems for solving Inverse Quasi-variational
   inequality problems", arXiv:2503.04590v1, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04590.DiffInclusion

import PaperLib.Analysis.ODE.FixedTimeDiscretization

/-!
# Consistent Forward-Euler Discretization (`arXiv:2503.04590`, Section 5.2)

Formalization of Theorem 5.2 (lines 715–739 of `main.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); Theorem 5.3 and Remark 5.1 follow in `IQVIPDiscretization.lean`:
- `IsDiffInclusionEulerSeq`: forward-Euler scheme `u_{n+1} ∈ u_n + λ Υ(u_n)` (Eq. (5.2)).
- `gargDiscretizationBound`: discrete trigonometric error envelope with strict horizon
  `n < ν π / (2 √(s₁ s₂) λ)` (i.e. `n < ⌈ν π / (2 λ √(s₁ s₂))⌉`, repaired from
  `n ≤ ⌈ν π / (2 λ √(s₁ s₂))⌉`; see `README.md#formalization-notes`).
- `garg_diffInclusion_euler_consistent` (**Theorem 5.2**, citing Garg et al. 2021):
  under the hypotheses of Theorem 5.1 together with quadratic lower growth `V(u) ≥ c ‖u - ū‖²`
  (`c > 0`), for every `u₀` and `ε > 0` there exists `λ* > 0` such that every forward-Euler
  trajectory with `λ ∈ (0, λ*]` satisfies `‖u_n - ū‖ < gargDiscretizationBound c s₁ s₂ ν λ ε n`
  for all `n ≥ 1`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2503_04590

/-! ### 1. Forward-Euler Discretization and Discrete Error Envelope (Section 5.2) -/

section EulerDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward-Euler discretization sequence `u_{n+1} ∈ u_n + λ Υ(u_n)` (Eq. (5.2),
lines 716–719 of `main.tex`) for the differential inclusion `\dot{u} ∈ Υ(u)` starting at `u₀`.
-/
@[expose] def IsDiffInclusionEulerSeq (Υ : H → Set H) (lam : ℝ) (u₀ : H) (u : ℕ → H) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, ∃ v ∈ Υ (u n), u (n + 1) = u n + lam • v

/-- Characterization of `IsDiffInclusionEulerSeq`. -/
@[simp, grind =]
theorem isDiffInclusionEulerSeq_iff {Υ : H → Set H} {lam : ℝ} {u₀ : H} {u : ℕ → H} :
    IsDiffInclusionEulerSeq Υ lam u₀ u ↔
      u 0 = u₀ ∧ ∀ n : ℕ, ∃ v ∈ Υ (u n), u (n + 1) = u n + lam • v :=
  Iff.rfl

/-- Discrete error upper bound (Theorem 5.2, lines 733–738 of `main.tex`) with
strict horizon `(n : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam)`.
-/
@[expose] noncomputable def gargDiscretizationBound (c s₁ s₂ ν lam eps : ℝ) (n : ℕ) : ℝ :=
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
@[expose] def IsStrongSetValuedLyapunovDissipation (Υ : H → Set H) (V : H → ℝ) (uBar : H)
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

/-! ### 2. Piecewise-Linear Euler Interpolation -/

section EulerInterpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Piecewise-linear continuous interpolation of a discrete sequence `u : ℕ → H` with constant
stepsize `lam > 0`: on each interval `[m * lam, (m + 1) * lam]`, `piecewiseLinearEuler lam u`
interpolates linearly from `u m` to `u (m + 1)`. -/
@[expose] noncomputable def piecewiseLinearEuler (lam : ℝ) (u : ℕ → H) (t : ℝ) : H :=
  let m : ℕ := Nat.floor (max 0 (t / lam))
  u m + (t - (m : ℝ) * lam) • ((1 / lam) • (u (m + 1) - u m))

end EulerInterpolation

/-! ### 3. Consistent Discretization of Differential Inclusions (Theorem 5.2) -/

section Theorem52

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between the strict real step horizon `(n : ℝ) < π ν / (2 √(s₁ s₂) λ)` and the
sharp ceiling inequality `n < ⌈ν π / (2 λ √(s₁ s₂))⌉` (repaired from `n ≤ ⌈...⌉`; see
`README.md#formalization-notes`). -/
theorem gargDiscretizationBound_lt_ceil_iff {s₁ s₂ ν lam : ℝ} (n : ℕ) :
    (n : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam) ↔
      n < Nat.ceil (ν * Real.pi / (2 * lam * Real.sqrt (s₁ * s₂))) := by
  have heq : Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam) =
      ν * Real.pi / (2 * lam * Real.sqrt (s₁ * s₂)) := by ring
  rw [heq, Nat.lt_ceil]

/-- **Theorem 5.2** (lines 722–739 of `main.tex`, citing Garg et al. 2021):
under the hypotheses of Theorem 5.1 on a finite-dimensional real Hilbert space `H` together with the
quadratic lower growth condition `V(u) ≥ c ‖u - ū‖²` (`c > 0`), for every initial state `u₀` and
every tolerance `ε > 0`, there exists a threshold stepsize `λ* > 0` such that for all `λ ∈ (0, λ*]`
and every forward-Euler sequence `u_{n+1} ∈ u_n + λ Υ(u_n)` starting at `u₀`,
`‖u_n - ū‖ < gargDiscretizationBound c s₁ s₂ ν λ ε n` for all `n ≥ 1`. -/
theorem garg_diffInclusion_euler_consistent [FiniteDimensional ℝ H] {Υ : H → Set H} {uBar : H}
    {V : H → ℝ} {s₁ s₂ ν c : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (huBar : (0 : H) ∈ Υ uBar)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν) (hc : 0 < c)
    (hV_zero : V uBar = 0) (hV_pos : ∀ u, u ≠ uBar → 0 < V u)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uBar + x)))
    (hV_lip : LocallyLipschitz V) (hV_reg : IsClarkeRegular V)
    (hV_diss : ∀ u : H, u ≠ uBar → ∀ w ∈ diffInclusionLieDerivSet Υ V u,
      w ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν)))
    (hquad : ∀ u : H, c * ‖u - uBar‖ ^ 2 ≤ V u)
    (u₀ : H) {eps : ℝ} (heps : 0 < eps) :
    ∃ lamStar > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lamStar →
      ∀ u : ℕ → H, IsDiffInclusionEulerSeq Υ lam u₀ u →
        ∀ n : ℕ, 1 ≤ n → ‖u n - uBar‖ < gargDiscretizationBound c s₁ s₂ ν lam eps n := by
  have hV_rad' : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - uBar‖ → R ≤ V z := by
    intro R
    obtain ⟨r, hr_pos, hr⟩ := hV_rad R
    exact ⟨r, hr_pos, fun z hz ↦ by simpa [add_sub_cancel] using hr (z - uBar) hz⟩
  have hV_loc : ∀ z : H, VariationalAnalysis.IsLocallyLipschitzAt V z := by
    intro z
    obtain ⟨K, U, hU, hlip⟩ := hV_lip z
    exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨U, hU, hlip⟩⟩
  have hV_reg_ode : ODE.IsClarkeRegular V := by
    intro z w
    obtain ⟨d, hd_eq, hd_tendsto⟩ := hV_reg z w
    rwa [← hd_eq, EReal.toReal_coe]
  obtain ⟨lamStar, hlamStar_pos, hbound⟩ := ODE.exists_stepsize_bound_fixedTime_euler
    hΥ huBar hV_lip.continuous hV_zero hV_pos hV_rad' hV_loc hV_reg_ode hc hquad
    (fun z hz x hx ↦ hV_diss z hz x hx) hs₁ hs₂ hν u₀ heps
  refine ⟨lamStar, hlamStar_pos, fun lam hlam_pos hlam_le u heuler n hn1 ↦ ?_⟩
  have heuler' : ∀ m : ℕ, u (m + 1) ∈ (fun w ↦ {w} + lam • Υ w) (u m) := by
    intro m
    obtain ⟨v, hv_mem, hv_eq⟩ := heuler.2 m
    rw [hv_eq]
    exact Set.add_mem_add rfl (Set.smul_mem_smul_set hv_mem)
  obtain ⟨h_lt, h_ge⟩ := hbound lam ⟨hlam_pos, hlam_le⟩ u heuler.1 heuler'
  rw [gargDiscretizationBound_def]
  split_ifs with hcond
  · have hn_lt := (gargDiscretizationBound_lt_ceil_iff n).mp hcond
    have hres := h_lt n hn1 hn_lt
    simpa [mul_assoc] using hres
  · have hn_ge : Nat.ceil (ν * Real.pi / (2 * lam * Real.sqrt (s₁ * s₂))) ≤ n := by
      rw [← not_lt]
      exact fun hlt ↦ hcond ((gargDiscretizationBound_lt_ceil_iff n).mpr hlt)
    exact h_ge n hn_ge

end Theorem52

end Papers.arxiv_2503_04590
