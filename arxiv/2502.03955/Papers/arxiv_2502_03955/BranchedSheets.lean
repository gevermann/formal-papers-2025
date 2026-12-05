module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HolomorphicGermSpace
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2502_03955.BranchedSheetsBase

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Étale Riemann Surface Lift, Infinite-Sheetedness, and Figures 1–3 Monodromy

Formalization of the Poincaré–Volterra étale Riemann surface lift into
`Complex.HolomorphicGermSpace ℂ`, infinite-sheetedness over `ℂ`, and explicit quadratic
monodromy for Figures 1–3 (`HalburdKLM.tex:675-899`, `Picture4.png`–`Picture6.png`) of
`arXiv:2502.03955v1`, proved under standard Lean axioms:

- **Étale germ surface lifts**: `branchedSurfaceRoot`, `sheetGerm`, `sheetGermOpen`,
  `sheetLift`, single-sheet connectedness, and tag injectivity over `slitRight (rHat lam h0 h1)`.
- **Slit-ball square roots & analytic path-lifting**: `slitLeftBall`, `slitRightBall`,
  `circleLoop`, `IsGermAnalyticContinuation`, uniqueness of path lifting in
  `Complex.HolomorphicGermSpace ℂ`, and holomorphic pullback along quadratic equations.
- **Infinite-sheeted Riemann surface & Figures 1–3 monodromy**:
  `mem_connectedComponent_sheetGerm`, `branchedSurface_infinite_fiber`, `monodromy_fig1_rHat`,
  `monodromy_fig2_rHat_div_lam`, `monodromy_fig3_rHat_div_lam_sq`, `monodromy_general_step`, and
  the Section 7 summary theorem `sec7_auto_lambdasmall_riemann_surface`.
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter Metric Set Topology unitInterval

section GermSurfaceLift

/-- Root holomorphic germ of `gSeries lam (-1)` at `0 : ℂ` (`HalburdKLM.tex:675`). -/
@[expose] noncomputable def branchedSurfaceRoot (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    Complex.HolomorphicGermSpace ℂ :=
  Complex.HolomorphicGermSpace.ofAnalyticAt (analyticAt_gSeries_zero h0 h1 (-1))

theorem branchedSurfaceRoot_def (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    branchedSurfaceRoot lam h0 h1 =
      Complex.HolomorphicGermSpace.ofAnalyticAt (analyticAt_gSeries_zero h0 h1 (-1)) := by
  rw [branchedSurfaceRoot]

@[simp]
theorem proj_branchedSurfaceRoot (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (branchedSurfaceRoot lam h0 h1).proj = 0 := by rw [branchedSurfaceRoot_def]; rfl

@[simp]
theorem eval_branchedSurfaceRoot (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (branchedSurfaceRoot lam h0 h1).eval = 0 := by rw [branchedSurfaceRoot_def]; simp

/-- Holomorphic germ of sheet `t : SheetTag` at `w ∈ sheetDomain lam h0 h1 t`. -/
@[expose] noncomputable def sheetGerm (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag)
    (w : ℂ) (hw : w ∈ sheetDomain lam h0 h1 t) : Complex.HolomorphicGermSpace ℂ :=
  Complex.HolomorphicGermSpace.ofAnalyticAt (analyticOnNhd_sheetFn h0 h1 t w hw)

theorem sheetGerm_def (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) (w : ℂ)
    (hw : w ∈ sheetDomain lam h0 h1 t) :
    sheetGerm lam h0 h1 t w hw =
      Complex.HolomorphicGermSpace.ofAnalyticAt (analyticOnNhd_sheetFn h0 h1 t w hw) := by
  rw [sheetGerm]

@[simp]
theorem sheetGerm_proj (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) (w : ℂ)
    (hw : w ∈ sheetDomain lam h0 h1 t) :
    (sheetGerm lam h0 h1 t w hw).proj = w := by rw [sheetGerm_def]; rfl

@[simp]
theorem sheetGerm_eval (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) (w : ℂ)
    (hw : w ∈ sheetDomain lam h0 h1 t) :
    (sheetGerm lam h0 h1 t w hw).eval = sheetFn lam h0 h1 t w := by rw [sheetGerm_def]; rfl

theorem sheetGerm_eq_of_eq {lam : ℝ} {h0 : 0 < lam} {h1 : lam < 1} {t : SheetTag}
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sheetDomain lam h0 h1 t) (hw₂ : w₂ ∈ sheetDomain lam h0 h1 t)
    (h : w₁ = w₂) :
    sheetGerm lam h0 h1 t w₁ hw₁ = sheetGerm lam h0 h1 t w₂ hw₂ := by
  subst h; rw [sheetGerm_def]

@[simp]
theorem sheetGerm_none_zero (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    sheetGerm lam h0 h1 none 0 (zero_mem_sheetDomain h0 h1 none) =
      branchedSurfaceRoot lam h0 h1 := by
  rw [sheetGerm_def, branchedSurfaceRoot_def,
    Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff]
  refine ⟨rfl, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (rHat_pos h0 h1)] with w hw
  rw [sheetFn_none, hZero_eqOn_gSeries h0 h1 hw]

/-- Open domain of sheet `t : SheetTag` as `TopologicalSpace.Opens ℂ`. -/
@[expose] noncomputable def sheetGermOpen (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (t : SheetTag) : TopologicalSpace.Opens ℂ :=
  ⟨sheetDomain lam h0 h1 t, isOpen_sheetDomain h0 h1 t⟩

@[simp]
theorem coe_sheetGermOpen (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    (sheetGermOpen lam h0 h1 t : Set ℂ) = sheetDomain lam h0 h1 t := rfl

/-- Continuous holomorphic lift of sheet `t` into `Complex.HolomorphicGermSpace ℂ`. -/
@[expose] noncomputable def sheetLift (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    sheetGermOpen lam h0 h1 t → Complex.HolomorphicGermSpace ℂ :=
  Complex.HolomorphicGermSpace.germLiftOfAnalyticOnNhd (sheetGermOpen lam h0 h1 t)
    (analyticOnNhd_sheetFn h0 h1 t)

@[simp]
theorem sheetLift_apply (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag)
    (z : sheetGermOpen lam h0 h1 t) :
    sheetLift lam h0 h1 t z = sheetGerm lam h0 h1 t z.1 z.2 := rfl

theorem continuous_sheetLift (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    Continuous (sheetLift lam h0 h1 t) :=
  Complex.HolomorphicGermSpace.continuous_germLiftOfAnalyticOnNhd _ _

/-- All germs on a fixed sheet `t` lie in the same connected component. -/
theorem connectedComponent_sheetGerm {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag)
    {w : ℂ} (hw : w ∈ sheetDomain lam h0 h1 t) :
    connectedComponent (sheetGerm lam h0 h1 t w hw) =
      connectedComponent (sheetGerm lam h0 h1 t 0 (zero_mem_sheetDomain h0 h1 t)) := by
  have _ : ConnectedSpace (sheetGermOpen lam h0 h1 t) :=
    Subtype.connectedSpace ⟨⟨0, zero_mem_sheetDomain h0 h1 t⟩, isPreconnected_sheetDomain h0 h1 t⟩
  have him : IsPreconnected (Set.range (sheetLift lam h0 h1 t)) := by
    simpa [Set.image_univ] using isPreconnected_univ.image (sheetLift lam h0 h1 t)
      (continuous_sheetLift lam h0 h1 t).continuousOn
  exact (connectedComponent_eq (him.subset_connectedComponent
    ⟨⟨0, zero_mem_sheetDomain h0 h1 t⟩, rfl⟩ ⟨⟨w, hw⟩, rfl⟩)).symm

/-- Every `w ∈ slitRight (rHat lam h0 h1)` lies in `sheetDomain lam h0 h1 t` for all `t`. -/
theorem slitRight_subset_sheetDomain {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    slitRight (rHat lam h0 h1) ⊆ sheetDomain lam h0 h1 t := by
  rw [← sheetDomain_none lam h0 h1]
  exact sheetDomain_mono h0 h1 (by simp)

/-- Distinct `SheetTag`s determine distinct holomorphic germs throughout their common domain. -/
theorem sheetGerm_inj_on_tag {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {t₁ t₂ : SheetTag}
    {w : ℂ} (hw₁ : w ∈ sheetDomain lam h0 h1 t₁) (hw₂ : w ∈ sheetDomain lam h0 h1 t₂)
    (heq : sheetGerm lam h0 h1 t₁ w hw₁ = sheetGerm lam h0 h1 t₂ w hw₂) : t₁ = t₂ := by
  have hev : sheetFn lam h0 h1 t₁ =ᶠ[𝓝 w] sheetFn lam h0 h1 t₂ :=
    ((Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff _ _).1 heq).2
  let d : ℕ := min t₁.depth t₂.depth
  let U : Set ℂ := slitRight (rHat lam h0 h1 * lam ^ (-(d : ℤ)))
  have hU_sub₁ : U ⊆ sheetDomain lam h0 h1 t₁ := by
    rw [sheetDomain_def]; exact slitRight_mono (rHat_zpow_mono h0 h1 (min_le_left _ _))
  have hU_sub₂ : U ⊆ sheetDomain lam h0 h1 t₂ := by
    rw [sheetDomain_def]; exact slitRight_mono (rHat_zpow_mono h0 h1 (min_le_right _ _))
  have hwU : w ∈ U := by
    rw [mem_sheetDomain_iff] at hw₁ hw₂
    rcases le_total t₁.depth t₂.depth with hle | hle
    · have hd : d = t₁.depth := min_eq_left hle
      dsimp only [U]; rw [hd]; exact hw₁
    · have hd : d = t₂.depth := min_eq_right hle
      dsimp only [U]; rw [hd]; exact hw₂
  have hEq : Set.EqOn (sheetFn lam h0 h1 t₁) (sheetFn lam h0 h1 t₂) U :=
    ((analyticOnNhd_sheetFn h0 h1 t₁).mono hU_sub₁).eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_sheetFn h0 h1 t₂).mono hU_sub₂) (isPreconnected_slitRight _) hwU hev
  exact sheetFn_zero_injective h0 h1
    (hEq (zero_mem_slitRight (mul_pos (rHat_pos h0 h1) (zpow_pos h0 _))))

end GermSurfaceLift

section SlitBallsAndSqrt

/-- Open disk `Metric.ball (c : ℂ) r` slit along `(-∞, c]`. -/
@[expose] noncomputable def slitLeftBall (c r : ℝ) : Set ℂ :=
  Metric.ball (c : ℂ) r ∩ {w : ℂ | w - (c : ℂ) ∈ Complex.slitPlane}

theorem slitLeftBall_def (c r : ℝ) :
    slitLeftBall c r = Metric.ball (c : ℂ) r ∩ {w : ℂ | w - (c : ℂ) ∈ Complex.slitPlane} := by
  rw [slitLeftBall]

@[simp]
theorem mem_slitLeftBall_iff {c r : ℝ} {w : ℂ} :
    w ∈ slitLeftBall c r ↔ ‖w - (c : ℂ)‖ < r ∧ (0 < (w - (c : ℂ)).re ∨ (w - (c : ℂ)).im ≠ 0) := by
  simp [slitLeftBall_def, Metric.mem_ball, dist_eq_norm, Complex.mem_slitPlane_iff]

theorem isOpen_slitLeftBall (c r : ℝ) : IsOpen (slitLeftBall c r) :=
  Metric.isOpen_ball.inter
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))

/-- Open disk `Metric.ball (c : ℂ) r` slit along `[c, +∞)`. -/
@[expose] noncomputable def slitRightBall (c r : ℝ) : Set ℂ :=
  Metric.ball (c : ℂ) r ∩ {w : ℂ | (c : ℂ) - w ∈ Complex.slitPlane}

theorem slitRightBall_def (c r : ℝ) :
    slitRightBall c r = Metric.ball (c : ℂ) r ∩ {w : ℂ | (c : ℂ) - w ∈ Complex.slitPlane} := by
  rw [slitRightBall]

@[simp]
theorem mem_slitRightBall_iff {c r : ℝ} {w : ℂ} :
    w ∈ slitRightBall c r ↔
      ‖w - (c : ℂ)‖ < r ∧ ((w - (c : ℂ)).re < 0 ∨ (w - (c : ℂ)).im ≠ 0) := by
  simp only [slitRightBall_def, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm,
    Set.mem_ofPred_eq, Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, sub_pos,
    sub_lt_zero, sub_ne_zero]
  exact and_congr_right fun _ ↦ or_congr_right ne_comm

theorem isOpen_slitRightBall (c r : ℝ) : IsOpen (slitRightBall c r) :=
  Metric.isOpen_ball.inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

theorem slitRightBall_subset_slitRight {c r : ℝ} :
    slitRightBall c r ⊆ slitRight c := fun _ hw ↦ by
  rw [mem_slitRight_iff]
  rcases (mem_slitRightBall_iff.mp hw).2 with hre | him
  · right; simpa using hre
  · left; simpa using him

end SlitBallsAndSqrt

section AnalyticPathLifting

/-- Circular path `t ↦ c + ρ * I * exp (2π * turns * t * I)` starting and ending at
`c + ρ * I`. -/
@[expose] noncomputable def circleLoop (c : ℂ) (ρ : ℝ) (turns : ℕ) :
    Path (c + (ρ : ℂ) * Complex.I) (c + (ρ : ℂ) * Complex.I) where
  toFun t := c + (ρ : ℂ) * Complex.I * Complex.exp ((2 * Real.pi * turns * t : ℝ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    have h : ((2 * Real.pi * (turns : ℝ) * ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * Complex.I =
        (turns : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Set.Icc.coe_one]; push_cast; ring
    rw [h, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem circleLoop_apply (c : ℂ) (ρ : ℝ) (turns : ℕ) (t : unitInterval) :
    circleLoop c ρ turns t =
      c + (ρ : ℂ) * Complex.I * Complex.exp ((2 * Real.pi * turns * t : ℝ) * Complex.I) := rfl

/-- Analytic continuation along `γ : Path w₀ w₁` from germ `x₀` to `x₁`. -/
def IsGermAnalyticContinuation {w₀ w₁ : ℂ} (γ : Path w₀ w₁)
    (x₀ x₁ : Complex.HolomorphicGermSpace ℂ) : Prop :=
  ∃ Γ : Path x₀ x₁, ∀ t : unitInterval, (Γ t).proj = γ t

@[simp]
theorem isGermAnalyticContinuation_iff {w₀ w₁ : ℂ} (γ : Path w₀ w₁)
    (x₀ x₁ : Complex.HolomorphicGermSpace ℂ) :
    IsGermAnalyticContinuation γ x₀ x₁ ↔
      ∃ Γ : Path x₀ x₁, ∀ t : unitInterval, (Γ t).proj = γ t :=
  Iff.rfl

theorem isGermAnalyticContinuation_trans {w₀ w₁ w₂ : ℂ} {γ₁ : Path w₀ w₁} {γ₂ : Path w₁ w₂}
    {x₀ x₁ x₂ : Complex.HolomorphicGermSpace ℂ}
    (h₁ : IsGermAnalyticContinuation γ₁ x₀ x₁)
    (h₂ : IsGermAnalyticContinuation γ₂ x₁ x₂) :
    IsGermAnalyticContinuation (γ₁.trans γ₂) x₀ x₂ := by
  obtain ⟨Γ₁, hΓ₁⟩ := h₁; obtain ⟨Γ₂, hΓ₂⟩ := h₂
  refine ⟨Γ₁.trans Γ₂, fun t ↦ ?_⟩
  simp only [Path.trans_apply]; split_ifs <;> [exact hΓ₁ _; exact hΓ₂ _]

/-- Uniqueness of analytic continuation along a path in `Complex.HolomorphicGermSpace ℂ`. -/
theorem germAnalyticContinuation_unique {w₀ w₁ : ℂ} {γ : Path w₀ w₁}
    {x₀ x₁ x₁' : Complex.HolomorphicGermSpace ℂ}
    {Γ₁ : Path x₀ x₁} {Γ₂ : Path x₀ x₁'}
    (h₁ : ∀ t : unitInterval, (Γ₁ t).proj = γ t)
    (h₂ : ∀ t : unitInterval, (Γ₂ t).proj = γ t) :
    x₁ = x₁' := by
  let S : Set unitInterval := {t | Γ₁ t = Γ₂ t}
  have hS_closed : IsClosed S := isClosed_eq Γ₁.continuous Γ₂.continuous
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨e, hte, hproj_eq⟩ := Complex.HolomorphicGermSpace.isLocalHomeomorph_proj (Γ₁ t)
    have hteq : Γ₁ t = Γ₂ t := ht
    refine ⟨Γ₁ ⁻¹' e.source ∩ Γ₂ ⁻¹' e.source, fun s ⟨hs₁, hs₂⟩ ↦ ?_,
      (e.open_source.preimage Γ₁.continuous).inter (e.open_source.preimage Γ₂.continuous),
      ⟨hte, by change Γ₂ t ∈ e.source; rw [← hteq]; exact hte⟩⟩
    exact e.injOn hs₁ hs₂ (by rw [← hproj_eq]; exact (h₁ s).trans (h₂ s).symm)
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, by simp [S]⟩
  simpa [S] using (hS_univ ▸ Set.mem_univ (1 : unitInterval) : (1 : unitInterval) ∈ S)

theorem isGermAnalyticContinuation_unique {w₀ w₁ : ℂ} {γ : Path w₀ w₁}
    {x₀ x₁ x₁' : Complex.HolomorphicGermSpace ℂ}
    (h₁ : IsGermAnalyticContinuation γ x₀ x₁)
    (h₂ : IsGermAnalyticContinuation γ x₀ x₁') : x₁ = x₁' := by
  obtain ⟨Γ₁, hΓ₁⟩ := h₁; obtain ⟨Γ₂, hΓ₂⟩ := h₂
  exact germAnalyticContinuation_unique hΓ₁ hΓ₂

/-- Any analytic function `F` on open `U` lifts a path `γ` in `U` to `HolomorphicGermSpace ℂ`. -/
theorem isGermAnalyticContinuation_of_analyticOnNhd {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) {w₀ w₁ : ℂ} (γ : Path w₀ w₁) (hγ : ∀ t, γ t ∈ U)
    (hw₀ : w₀ ∈ U := γ.source ▸ hγ 0) (hw₁ : w₁ ∈ U := γ.target ▸ hγ 1) :
    IsGermAnalyticContinuation γ (Complex.HolomorphicGermSpace.ofAnalyticAt (hF w₀ hw₀))
      (Complex.HolomorphicGermSpace.ofAnalyticAt (hF w₁ hw₁)) := by
  let V : TopologicalSpace.Opens ℂ := ⟨U, hU⟩
  let γV : C(unitInterval, V) := ⟨fun t ↦ ⟨γ t, hγ t⟩, γ.continuous.subtype_mk hγ⟩
  let Γfn := Complex.HolomorphicGermSpace.germLiftOfAnalyticOnNhd V hF ∘ γV
  refine ⟨⟨⟨Γfn, (Complex.HolomorphicGermSpace.continuous_germLiftOfAnalyticOnNhd V hF).comp
    γV.continuous⟩, ?_, ?_⟩, fun _ ↦ rfl⟩
  · change Complex.HolomorphicGermSpace.ofAnalyticAt (hF (γ 0) (hγ 0)) =
      Complex.HolomorphicGermSpace.ofAnalyticAt (hF w₀ hw₀)
    exact (Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff _ _).2 ⟨γ.source, EventuallyEq.rfl⟩
  · change Complex.HolomorphicGermSpace.ofAnalyticAt (hF (γ 1) (hγ 1)) =
      Complex.HolomorphicGermSpace.ofAnalyticAt (hF w₁ hw₁)
    exact (Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff _ _).2 ⟨γ.target, EventuallyEq.rfl⟩

theorem isGermAnalyticContinuation_circleLoop_two_of_one {c : ℂ} {ρ : ℝ}
    {x₀ x₁ x₂ : Complex.HolomorphicGermSpace ℂ}
    (h₁ : IsGermAnalyticContinuation (circleLoop c ρ 1) x₀ x₁)
    (h₂ : IsGermAnalyticContinuation (circleLoop c ρ 1) x₁ x₂) :
    IsGermAnalyticContinuation (circleLoop c ρ 2) x₀ x₂ := by
  obtain ⟨Γ₁, hΓ₁⟩ := h₁; obtain ⟨Γ₂, hΓ₂⟩ := h₂
  refine ⟨Γ₁.trans Γ₂, fun t ↦ ?_⟩
  simp only [Path.trans_apply, circleLoop_apply]
  split_ifs with ht
  · rw [hΓ₁]; simp only [circleLoop_apply]
    congr 3; push_cast; ring_nf
  · rw [hΓ₂]; simp only [circleLoop_apply]
    congr 2
    have hmul : Complex.exp ((2 * Real.pi * (1 : ℕ) * (2 * (t : ℝ) - 1) : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * (2 : ℕ) * (t : ℝ) : ℝ) * Complex.I) := by
      have harg : ((2 * Real.pi * (1 : ℕ) * (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (2 : ℕ) * (t : ℝ) : ℝ) : ℂ) * Complex.I +
            (-(2 * (Real.pi : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    rw [hmul]

end AnalyticPathLifting

section MonodromyFigs123

private lemma eq_or_eq_neg_lam_sub_of_sq_eq {lam : ℝ} {U : Set ℂ} {f g : ℂ → ℂ} {w : ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hwU : w ∈ U)
    (hf_an : AnalyticOnNhd ℂ f U) (hg_an : AnalyticOnNhd ℂ g U)
    (hf_eq : ∀ z ∈ U, f z ^ 2 + (lam : ℂ) * f z = g z ^ 2 + (lam : ℂ) * g z) :
    Set.EqOn f g U ∨ Set.EqOn f (fun z ↦ -(lam : ℂ) - g z) U := by
  by_cases hdiff0 : Set.EqOn (fun z ↦ f z - g z) 0 U
  · left; intro z hz; exact sub_eq_zero.mp (hdiff0 hz)
  · right
    have hnot_sum : ∀ᶠ z in 𝓝[≠] w, f z - g z ≠ 0 := by
      have hne_pt : ∃ z₀ ∈ U, f z₀ - g z₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hdiff0 fun z hz ↦ hall z hz
      obtain ⟨z₀, hz₀U, hne₀⟩ := hne_pt
      by_contra hfreq; rw [Filter.not_eventually] at hfreq
      exact hne₀ ((hf_an.sub hg_an).eqOn_zero_of_preconnected_of_frequently_eq_zero
        hU_conn hwU (by simpa using hfreq) hz₀U)
    have hsum_ev0 : ∀ᶠ z in 𝓝[≠] w, f z + g z + (lam : ℂ) = 0 := by
      filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hwU), hnot_sum] with z hzU hne
      exact (mul_eq_zero.mp (by linear_combination hf_eq z hzU :
        (f z - g z) * (f z + g z + (lam : ℂ)) = 0)).resolve_left hne
    have hsum0 :=
      ((hf_an.add hg_an).add analyticOnNhd_const).eqOn_zero_of_preconnected_of_frequently_eq_zero
        hU_conn hwU hsum_ev0.frequently
    intro z hz; have := hsum0 hz; dsimp at this; linear_combination this

private noncomputable def circleHalf1 (c : ℂ) (ρ : ℝ) :
    Path (c + (ρ : ℂ) * Complex.I) (c - (ρ : ℂ) * Complex.I) where
  toFun t := c + (ρ : ℂ) * Complex.I * Complex.exp ((Real.pi * (t : ℝ) : ℝ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by rw [Set.Icc.coe_one, mul_one, Complex.exp_pi_mul_I]; ring

private noncomputable def circleHalf2 (c : ℂ) (ρ : ℝ) :
    Path (c - (ρ : ℂ) * Complex.I) (c + (ρ : ℂ) * Complex.I) where
  toFun t := c + (ρ : ℂ) * Complex.I *
    Complex.exp ((Real.pi * ((t : ℝ) + 1) : ℝ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by rw [Set.Icc.coe_zero, zero_add, mul_one, Complex.exp_pi_mul_I]; ring
  target' := by
    rw [Set.Icc.coe_one, show ((Real.pi * (1 + 1) : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]

private lemma circleHalf1_apply (c : ℂ) (ρ : ℝ) (t : unitInterval) :
    circleHalf1 c ρ t =
      c + (ρ : ℂ) * Complex.I * Complex.exp ((Real.pi * (t : ℝ) : ℝ) * Complex.I) := rfl

private lemma circleHalf2_apply (c : ℂ) (ρ : ℝ) (t : unitInterval) :
    circleHalf2 c ρ t =
      c + (ρ : ℂ) * Complex.I *
        Complex.exp ((Real.pi * ((t : ℝ) + 1) : ℝ) * Complex.I) := rfl

private lemma circleHalf1_trans_circleHalf2 (c : ℂ) (ρ : ℝ) :
    (circleHalf1 c ρ).trans (circleHalf2 c ρ) = circleLoop c ρ 1 := by
  ext t; simp only [Path.trans_apply, circleLoop_apply]
  split_ifs with ht
  · rw [circleHalf1_apply]; congr 3; simp; ring
  · rw [circleHalf2_apply]; congr 3; simp; ring

private lemma circleHalf1_mem_slitRightBall {c ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (t : unitInterval) : circleHalf1 (c : ℂ) ρ t ∈ slitRightBall c r := by
  rw [circleHalf1_apply, mem_slitRightBall_iff]
  have hexp : Complex.exp ((Real.pi * (t : ℝ) : ℝ) * Complex.I) =
      (Real.cos (Real.pi * t) : ℂ) + (Real.sin (Real.pi * t) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm : ‖(c : ℂ) + (ρ : ℂ) * Complex.I *
      Complex.exp ((Real.pi * (t : ℝ) : ℝ) * Complex.I) - (c : ℂ)‖ = ρ := by
    rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨by rw [hnorm]; exact hρr, ?_⟩
  rw [add_sub_cancel_left, hexp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
    mul_one]
  rcases eq_or_lt_of_le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)) with h0 | hs
  · right
    have hc : Real.cos (Real.pi * t) ≠ 0 := fun hc0 ↦ by
      have := Real.sin_sq_add_cos_sq (Real.pi * t); rw [← h0, hc0] at this; norm_num at this
    simpa using mul_ne_zero hρ.ne' hc
  · left; nlinarith

private lemma circleHalf2_mem_slitLeftBall {c ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (t : unitInterval) : circleHalf2 (c : ℂ) ρ t ∈ slitLeftBall c r := by
  rw [circleHalf2_apply, mem_slitLeftBall_iff]
  have hexp : Complex.exp ((Real.pi * ((t : ℝ) + 1) : ℝ) * Complex.I) =
      -((Real.cos (Real.pi * t) : ℂ) + (Real.sin (Real.pi * t) : ℂ) * Complex.I) := by
    rw [show (Real.pi * ((t : ℝ) + 1) : ℝ) = Real.pi * t + Real.pi by ring,
      Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm : ‖(c : ℂ) + (ρ : ℂ) * Complex.I *
      Complex.exp ((Real.pi * ((t : ℝ) + 1) : ℝ) * Complex.I) - (c : ℂ)‖ = ρ := by
    rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨by rw [hnorm]; exact hρr, ?_⟩
  rw [add_sub_cancel_left, hexp, mul_neg, Complex.neg_re, Complex.neg_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
    mul_one]
  rcases eq_or_lt_of_le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)) with h0 | hs
  · right
    have hc : Real.cos (Real.pi * t) ≠ 0 := fun hc0 ↦ by
      have := Real.sin_sq_add_cos_sq (Real.pi * t); rw [← h0, hc0] at this; norm_num at this
    simpa using mul_ne_zero (neg_ne_zero.mpr hρ.ne') hc
  · left; simpa using mul_pos hρ hs

private noncomputable def puiseuxPosQuad (δ : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) δ ∩ {ζ : ℂ | 0 < ζ.re ∧ 0 < ζ.im}

private lemma isOpen_puiseuxPosQuad (δ : ℝ) : IsOpen (puiseuxPosQuad δ) :=
  Metric.isOpen_ball.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im))

private lemma isPreconnected_puiseuxPosQuad (δ : ℝ) : IsPreconnected (puiseuxPosQuad δ) :=
  ((convex_ball (0 : ℂ) δ).inter
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0))).isPreconnected

private lemma puiseuxPosQuad_sq_im_pos {δ : ℝ} {ζ : ℂ} (hζ : ζ ∈ puiseuxPosQuad δ) :
    0 < (ζ ^ 2).im := by
  have hre : 0 < ζ.re := hζ.2.1; have him : 0 < ζ.im := hζ.2.2
  rw [sq, Complex.mul_im]; nlinarith

private lemma puiseuxPosQuad_mem_ball {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρδ : ρ < δ ^ 2) :
    (Real.sqrt ρ : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ∈ puiseuxPosQuad δ := by
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hexp : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; norm_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (Real.sqrt_lt' hδ).mpr hρδ
  · rw [hexp]
    have hre : ((Real.sqrt ρ : ℂ) *
        ((Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I)).re =
        Real.sqrt ρ * Real.cos (Real.pi / 4) := by
      simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre, Real.cos_pi_div_four]
    exact mul_pos hsqrt_pos (div_pos (Real.sqrt_pos.mpr two_pos) two_pos)
  · rw [hexp]
    have him : ((Real.sqrt ρ : ℂ) *
        ((Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I)).im =
        Real.sqrt ρ * Real.sin (Real.pi / 4) := by
      simp [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [him, Real.sin_pi_div_four]
    exact mul_pos hsqrt_pos (div_pos (Real.sqrt_pos.mpr two_pos) two_pos)

private lemma exists_puiseux_sqrt_on_ball {c : ℂ} {r : ℝ} (hr : 0 < r) {Φ : ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball c r)) (hΦc : Φ c ≠ 0) :
    ∃ δ > 0, δ ≤ r ∧ ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (Metric.ball c δ) ∧
      (∀ w ∈ Metric.ball c δ, S w ^ 2 = Φ w) ∧ (∀ w ∈ Metric.ball c δ, S w ≠ 0) := by
  have hcont : ContinuousAt (fun w ↦ (Φ w / Φ c).re) c :=
    Complex.continuous_re.continuousAt.comp
      (((hΦ c (Metric.mem_ball_self hr)).continuousAt).div_const (Φ c))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (lt_mem_nhds (by simp [div_self hΦc] : (0 : ℝ) < (Φ c / Φ c).re)))
  let δ := min r δ₀
  let s₀ := Complex.exp ((1 / 2 : ℂ) * Complex.log (Φ c))
  have hs₀_sq : s₀ ^ 2 = Φ c := by
    dsimp only [s₀]; rw [← Complex.exp_nat_mul]
    simpa [show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (Φ c)) = Complex.log (Φ c) by
      push_cast; ring] using Complex.exp_log hΦc
  refine ⟨δ, lt_min hr hδ₀_pos, min_le_left _ _,
    fun w ↦ s₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Φ w / Φ c)), fun w hw ↦ ?_,
    fun w hw ↦ ?_, fun _ _ ↦ mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)⟩
  · exact analyticAt_const.mul ((analyticAt_const.mul
      (((hΦ w (Metric.ball_subset_ball (min_le_left _ _) hw)).div analyticAt_const hΦc).clog
        (Complex.mem_slitPlane_iff.mpr
          (Or.inl (hδ₀ (Metric.ball_subset_ball (min_le_right _ _) hw)))))).cexp)
  · have hdiv_re : 0 < (Φ w / Φ c).re := hδ₀ (Metric.ball_subset_ball (min_le_right _ _) hw)
    have hdiv_ne : Φ w / Φ c ≠ 0 := fun hz ↦ by
      rw [hz, Complex.zero_re] at hdiv_re; exact lt_irrefl 0 hdiv_re
    rw [mul_pow, hs₀_sq, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (Φ w / Φ c)) =
        Complex.log (Φ w / Φ c) by push_cast; ring,
      Complex.exp_log hdiv_ne, mul_div_cancel₀ _ hΦc]

private structure PuiseuxSheetPair (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (m : ℕ) (δ : ℝ) where
  fn : ℂ → ℂ
  an : AnalyticOnNhd ℂ fn (Metric.ball (0 : ℂ) δ)
  val_zero_ne : fn 0 + (lam : ℂ) ^ 2 / 4 ≠ 0
  val_zero_im : (0 < m → (fn 0).im ≠ 0) ∧
    (m = 0 → (fn 0 + (lam : ℂ) ^ 2 / 4).re < 0 ∧ (fn 0 + (lam : ℂ) ^ 2 / 4).im = 0)
  tagA : SheetTag
  tagB : SheetTag
  depA : (m = 0 ∧ tagA = none) ∨ (1 ≤ m ∧ tagA.depth < m)
  depB : tagB.depth = m
  tagB_isSome : tagB.isSome
  eqA : ∀ ζ ∈ puiseuxPosQuad δ,
    fn ζ = sheetFn lam h0 h1 tagA ((rHat lam h0 h1 * lam ^ (-(m : ℤ)) : ℝ) + ζ ^ 2)
  eqB : ∀ ζ ∈ puiseuxPosQuad δ,
    fn (-ζ) = sheetFn lam h0 h1 tagB ((rHat lam h0 h1 * lam ^ (-(m : ℤ)) : ℝ) + ζ ^ 2)

private lemma puiseux_inductive_pairs {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ m : ℕ, ∃ δ > 0, ∃ L : List (PuiseuxSheetPair lam h0 h1 m δ),
      (∀ t : SheetTag, (m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m) →
        ∃ p ∈ L, p.tagA = t) ∧
      (∀ bs : List Bool, bs.length = m → ∃ p ∈ L, p.tagB = some bs) := by
  let r := rHat lam h0 h1
  have hr_pos : 0 < r := rHat_pos h0 h1
  intro m; induction m with
  | zero =>
    let r₀ : ℝ := (r / lam - r) / 2
    have hr₀_pos : 0 < r₀ :=
      half_pos (sub_pos.mpr ((lt_div_iff₀ h0).mpr (mul_lt_of_lt_one_right hr_pos h1)))
    let Φ : ℂ → ℂ := fun w ↦ gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4
    have hmaps_ball : Set.MapsTo (fun w : ℂ ↦ (lam : ℂ) * w)
        (Metric.ball (r : ℂ) r₀) (Metric.ball (0 : ℂ) r) := fun w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h0.le]
      have hnorm : ‖w‖ ≤ ‖w - (r : ℂ)‖ + r := by
        have h := norm_add_le (w - (r : ℂ)) (r : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at h; exact h
      have hw_lt : ‖w‖ < r / lam := by
        have h1' : ‖w - (r : ℂ)‖ < (r / lam - r) / 2 := hw
        have h2' : r < r / lam := (lt_div_iff₀ h0).mpr (mul_lt_of_lt_one_right hr_pos h1)
        linarith
      exact (mul_lt_mul_of_pos_left hw_lt h0).trans_eq (mul_div_cancel₀ r h0.ne')
    have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball (r : ℂ) r₀) :=
      ((analyticOnNhd_gSeries_ball_rHat h0 h1).comp (analyticOnNhd_const.mul analyticOnNhd_id)
        hmaps_ball).add analyticOnNhd_const
    obtain ⟨_, _, hΦr, hdΦr, _⟩ := claim1_branch_point_at_rHat h0 h1
    let ψ : ℂ → ℂ := dslope Φ (r : ℂ)
    have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball (r : ℂ) r₀) := hΦ_an.dslope (r : ℂ)
    let δ_pre : ℝ := Real.sqrt r₀
    have hδ_pre_pos : 0 < δ_pre := Real.sqrt_pos.mpr hr₀_pos
    have hsq_maps : Set.MapsTo (fun ζ : ℂ ↦ (r : ℂ) + ζ ^ 2)
        (Metric.ball (0 : ℂ) δ_pre) (Metric.ball (r : ℂ) r₀) := fun ζ hζ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hζ
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
      exact (pow_lt_pow_left₀ hζ (norm_nonneg ζ) two_ne_zero).trans_eq (Real.sq_sqrt hr₀_pos.le)
    let ψ_ζ : ℂ → ℂ := fun ζ ↦ ψ ((r : ℂ) + ζ ^ 2)
    have hψζ_an : AnalyticOnNhd ℂ ψ_ζ (Metric.ball (0 : ℂ) δ_pre) :=
      hψ_an.comp (analyticOnNhd_const.add (analyticOnNhd_id.pow 2)) hsq_maps
    obtain ⟨δ, hδ_pos, hδ_le, Q, hQ_an, hQ_sq, hQ_ne⟩ := exists_puiseux_sqrt_on_ball hδ_pre_pos
      hψζ_an (by simpa [ψ_ζ, ψ, dslope_same, Φ] using hdΦr)
    have hQ_even : ∀ ζ ∈ Metric.ball (0 : ℂ) δ, Q (-ζ) = Q ζ := by
      have hQ_neg_an : AnalyticOnNhd ℂ (fun ζ ↦ Q (-ζ)) (Metric.ball (0 : ℂ) δ) :=
        hQ_an.comp analyticOnNhd_id.neg fun ζ hζ ↦ by
          simpa [Metric.mem_ball, dist_zero_right] using hζ
      have hsum_ne : Q (-0) + Q 0 ≠ 0 := by
        rw [neg_zero, ← two_mul]
        exact mul_ne_zero two_ne_zero (hQ_ne 0 (Metric.mem_ball_self hδ_pos))
      have hcont : ContinuousAt (fun ζ : ℂ ↦ Q (-ζ) + Q ζ) 0 :=
        (hQ_neg_an 0 (Metric.mem_ball_self hδ_pos)).continuousAt.add
          (hQ_an 0 (Metric.mem_ball_self hδ_pos)).continuousAt
      refine hQ_neg_an.eqOn_of_preconnected_of_eventuallyEq hQ_an
        (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ_pos) ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos),
        hcont.eventually_ne hsum_ne] with ζ hζ hne
      have h1' := hQ_sq (-ζ) (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
      have h2' := hQ_sq ζ hζ
      dsimp [ψ_ζ] at h1' h2'; rw [neg_sq] at h1'
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1' - h2')).resolve_right hne)
    let fPos : ℂ → ℂ := fun ζ ↦ ζ * Q ζ - (lam : ℂ) / 2
    let fNeg : ℂ → ℂ := fun ζ ↦ -ζ * Q ζ - (lam : ℂ) / 2
    have hq_sub : ∀ ζ ∈ puiseuxPosQuad δ, (r : ℂ) + ζ ^ 2 ∈ slitRight r := fun ζ hζ ↦
      mem_slitRight_iff.mpr (Or.inl (by simpa using (puiseuxPosQuad_sq_im_pos hζ).ne'))
    have hζ0 := puiseuxPosQuad_mem_ball hδ_pos (half_pos (mul_pos hδ_pos hδ_pos))
      (half_lt_self (mul_pos hδ_pos hδ_pos) |>.trans_eq (sq δ).symm)
    have hfPos_fe : ∀ ζ ∈ puiseuxPosQuad δ,
        fPos ζ ^ 2 + (lam : ℂ) * fPos ζ = hZero lam h0 h1 ((lam : ℂ) * ((r : ℂ) + ζ ^ 2)) := by
      intro ζ hζ
      have hsq_val : (ζ * Q ζ) ^ 2 = Φ ((r : ℂ) + ζ ^ 2) := by
        rw [mul_pow, hQ_sq ζ hζ.1]; dsimp [ψ_ζ, ψ]
        have hsd := sub_smul_dslope_of_zero (f := Φ) hΦr ((r : ℂ) + ζ ^ 2)
        rwa [add_sub_cancel_left] at hsd
      rw [hZero_eqOn_gSeries h0 h1 (hmaps_ball (hsq_maps (Metric.ball_subset_ball hδ_le hζ.1)))]
      dsimp [fPos]; linear_combination hsq_val
    have hdich := eq_or_eq_neg_lam_sub_of_sq_eq (isOpen_puiseuxPosQuad δ)
      (isPreconnected_puiseuxPosQuad δ) hζ0
      (((analyticOnNhd_id.mul hQ_an).sub analyticOnNhd_const).mono Set.inter_subset_left)
      ((analyticOnNhd_hZero h0 h1).comp (analyticOnNhd_const.add (analyticOnNhd_id.pow 2)) hq_sub)
      fun ζ hζ ↦ by
        change fPos ζ ^ 2 + (lam : ℂ) * fPos ζ =
          hZero lam h0 h1 ((r : ℂ) + ζ ^ 2) ^ 2 + (lam : ℂ) * hZero lam h0 h1 ((r : ℂ) + ζ ^ 2)
        rw [hfPos_fe ζ hζ, hZero_functional_eq h0 h1 _ (hq_sub ζ hζ)]; ring
    have hbase_neg : ∀ {f : ℂ → ℂ}, f 0 = -(lam : ℂ) / 2 →
        f 0 + (lam : ℂ) ^ 2 / 4 ≠ 0 ∧
        ((f 0 + (lam : ℂ) ^ 2 / 4).re < 0 ∧ (f 0 + (lam : ℂ) ^ 2 / 4).im = 0) := by
      intro f hf0
      have hval : f 0 + (lam : ℂ) ^ 2 / 4 = ((lam ^ 2 / 4 - lam / 2 : ℝ) : ℂ) := by
        rw [hf0]; push_cast; ring
      rw [hval, Ne, Complex.ofReal_eq_zero, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by nlinarith, by nlinarith, rfl⟩
    let mkZero (f : ℂ → ℂ) (han : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) δ))
        (hf0 : f 0 = -(lam : ℂ) / 2)
        (heqA : ∀ ζ ∈ puiseuxPosQuad δ, f ζ = sheetFn lam h0 h1 none ((r : ℂ) + ζ ^ 2))
        (heqB : ∀ ζ ∈ puiseuxPosQuad δ,
          f (-ζ) = sheetFn lam h0 h1 (some []) ((r : ℂ) + ζ ^ 2)) :
        ∃ δ' > 0, ∃ L : List (PuiseuxSheetPair lam h0 h1 0 δ'),
          (∀ t : SheetTag, (0 = 0 ∧ t = none ∨ 1 ≤ 0 ∧ t.depth < 0) →
            ∃ p ∈ L, p.tagA = t) ∧
          (∀ bs : List Bool, bs.length = 0 → ∃ p ∈ L, p.tagB = some bs) := by
      let p₀ : PuiseuxSheetPair lam h0 h1 0 δ :=
        { fn := f, an := han, val_zero_ne := (hbase_neg hf0).1,
          val_zero_im := ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ (hbase_neg hf0).2⟩,
          tagA := none, tagB := some [], depA := Or.inl ⟨rfl, rfl⟩, depB := by simp,
          tagB_isSome := rfl, eqA := by simpa [r] using heqA, eqB := by simpa [r] using heqB }
      refine ⟨δ, hδ_pos, [p₀], fun t ht ↦ ?_, fun bs hbs ↦ ?_⟩
      · rcases ht with ⟨_, rfl⟩ | ⟨h1', _⟩
        · exact ⟨p₀, by simp, rfl⟩
        · omega
      · obtain rfl : bs = [] := List.length_eq_zero_iff.mp hbs; exact ⟨p₀, by simp, rfl⟩
    rcases hdich with hpos_eq | hneg_eq
    · exact mkZero fPos ((analyticOnNhd_id.mul hQ_an).sub analyticOnNhd_const)
        (by dsimp [fPos]; ring)
        (fun ζ hζ ↦ by
          have h1' := hpos_eq hζ
          dsimp only [Function.comp_def, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq] at h1'
          rw [sheetFn_none]; exact h1')
        fun ζ hζ ↦ by
          have h1' : fPos (-ζ) = -(lam : ℂ) - fPos ζ := by
            dsimp [fPos]; rw [hQ_even ζ hζ.1]; ring
          have h2' : fPos ζ = hZero lam h0 h1 ((r : ℂ) + ζ ^ 2) := hpos_eq hζ
          rw [h1', h2']; simp [sheetFn_some_nil, hOne_apply]
    · exact mkZero fNeg ((analyticOnNhd_id.neg.mul hQ_an).sub analyticOnNhd_const)
        (by dsimp [fNeg]; ring)
        (fun ζ hζ ↦ by
          have h1' : fPos ζ = -(lam : ℂ) - hZero lam h0 h1 ((r : ℂ) + ζ ^ 2) := hneg_eq hζ
          have h2' : fNeg ζ = -(lam : ℂ) - fPos ζ := by dsimp [fPos, fNeg]; ring
          rw [h2', h1']; simp [sheetFn_none])
        fun ζ hζ ↦ by
          have h1' : fNeg (-ζ) = fPos ζ := by dsimp [fPos, fNeg]; rw [hQ_even ζ hζ.1]; ring
          have h2' : fPos ζ = -(lam : ℂ) - hZero lam h0 h1 ((r : ℂ) + ζ ^ 2) := hneg_eq hζ
          rw [h1']; simp only [sheetFn_some_nil, hOne_apply]; linear_combination h2'
  | succ m ih =>
    obtain ⟨δm, hδm_pos, Lm, hLm_A, hLm_B⟩ := ih
    let sqrtLam : ℝ := Real.sqrt lam
    have hsqrt_pos : 0 < sqrtLam := Real.sqrt_pos.mpr h0
    let r₁ : ℝ := δm / sqrtLam
    have hr₁_pos : 0 < r₁ := div_pos hδm_pos hsqrt_pos
    have hscale_ball : Set.MapsTo (fun ζ : ℂ ↦ (sqrtLam : ℂ) * ζ)
        (Metric.ball (0 : ℂ) r₁) (Metric.ball (0 : ℂ) δm) := fun ζ hζ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
      exact (mul_lt_mul_of_pos_left hζ hsqrt_pos).trans_eq (mul_div_cancel₀ _ hsqrt_pos.ne')
    have hscale_quad : ∀ {δ' : ℝ}, δ' ≤ r₁ → Set.MapsTo (fun ζ : ℂ ↦ (sqrtLam : ℂ) * ζ)
        (puiseuxPosQuad δ') (puiseuxPosQuad δm) := fun hδ' ζ hζ ↦
      ⟨hscale_ball (Metric.ball_subset_ball hδ' hζ.1),
        by simpa [Complex.mul_re] using mul_pos hsqrt_pos hζ.2.1,
        by simpa [Complex.mul_im] using mul_pos hsqrt_pos hζ.2.2⟩
    let cm : ℝ := r * lam ^ (-(m : ℤ))
    let cm1 : ℝ := r * lam ^ (-((m + 1 : ℕ) : ℤ))
    have hlam_sq_eq (ζ : ℂ) :
        (lam : ℂ) * ((cm1 : ℂ) + ζ ^ 2) = (cm : ℂ) + ((sqrtLam : ℂ) * ζ) ^ 2 := by
      rw [mul_add, mul_pow, ← Complex.ofReal_mul, rHat_zpow_succ_mul h0 h1 m,
        ← Complex.ofReal_pow, Real.sq_sqrt h0.le]
    have hex_common : ∀ K : List (PuiseuxSheetPair lam h0 h1 m δm),
        ∃ δ > 0, δ ≤ r₁ ∧ ∀ p ∈ K, ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (Metric.ball (0 : ℂ) δ) ∧
          (∀ ζ ∈ Metric.ball (0 : ℂ) δ, S ζ ^ 2 = p.fn ((sqrtLam : ℂ) * ζ) + (lam : ℂ) ^ 2 / 4) ∧
          (∀ ζ ∈ Metric.ball (0 : ℂ) δ, S ζ ≠ 0) := by
      intro K; induction K with
      | nil => exact ⟨r₁, hr₁_pos, le_rfl, fun _ h ↦ by simp at h⟩
      | cons p K ihK =>
        obtain ⟨δ₁, hδ₁_pos, _, hK⟩ := ihK
        let Φ : ℂ → ℂ := fun ζ ↦ p.fn ((sqrtLam : ℂ) * ζ) + (lam : ℂ) ^ 2 / 4
        have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball (0 : ℂ) r₁) :=
          (p.an.comp (analyticOnNhd_const.mul analyticOnNhd_id) hscale_ball).add
            analyticOnNhd_const
        obtain ⟨δ₀, hδ₀_pos, hδ₀_le, S₀, hS₀_an, hS₀_sq, hS₀_ne⟩ :=
          exists_puiseux_sqrt_on_ball hr₁_pos hΦ_an (by simpa [Φ] using p.val_zero_ne)
        refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, (min_le_left _ _).trans hδ₀_le, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxK
        · have hs := Metric.ball_subset_ball (x := (0 : ℂ)) (min_le_left δ₀ δ₁)
          exact ⟨S₀, hS₀_an.mono hs, fun ζ hζ ↦ hS₀_sq ζ (hs hζ), fun ζ hζ ↦ hS₀_ne ζ (hs hζ)⟩
        · obtain ⟨S', hS'_an, hS'_sq, hS'_ne⟩ := hK x hxK
          have hs := Metric.ball_subset_ball (x := (0 : ℂ)) (min_le_right δ₀ δ₁)
          exact ⟨S', hS'_an.mono hs, fun ζ hζ ↦ hS'_sq ζ (hs hζ), fun ζ hζ ↦ hS'_ne ζ (hs hζ)⟩
    obtain ⟨δ, hδ_pos, hδ_le, hsplit_all⟩ := hex_common Lm
    let Q := puiseuxPosQuad δ
    have hζ0 := puiseuxPosQuad_mem_ball hδ_pos (half_pos (mul_pos hδ_pos hδ_pos))
      (half_lt_self (mul_pos hδ_pos hδ_pos) |>.trans_eq (sq δ).symm)
    have hquad_dom : ∀ tc : SheetTag, tc.depth ≤ m + 1 → ∀ ζ ∈ Q,
        (cm1 : ℂ) + ζ ^ 2 ∈ sheetDomain lam h0 h1 tc := fun tc _ ζ hζ ↦ by
      rw [mem_sheetDomain_iff, mem_slitRight_iff]; left
      simpa using (puiseuxPosQuad_sq_im_pos hζ).ne'
    have hpair_child : ∀ {tp : SheetTag} (htp : tp.depth ≤ m)
        {G₀ G₁ : ℂ → ℂ} (hG₀_an : AnalyticOnNhd ℂ G₀ (Metric.ball (0 : ℂ) δ))
        (hG₀_add : ∀ ζ ∈ Metric.ball (0 : ℂ) δ, G₀ ζ + G₁ ζ = -(lam : ℂ))
        (hG₀_fe : ∀ ζ ∈ Q, G₀ ζ ^ 2 + (lam : ℂ) * G₀ ζ =
          sheetFn lam h0 h1 tp ((lam : ℂ) * ((cm1 : ℂ) + ζ ^ 2))),
        ∃ c₀ c₁ : SheetTag, c₀.depth ≤ tp.depth + 1 ∧ c₁.depth ≤ tp.depth + 1 ∧
          (∀ bs : List Bool, tp = some bs →
            (c₀ = some (bs ++ [false]) ∧ c₁ = some (bs ++ [true])) ∨
            (c₀ = some (bs ++ [true]) ∧ c₁ = some (bs ++ [false]))) ∧
          (tp = none → (c₀ = none ∧ c₁ = some []) ∨ (c₀ = some [] ∧ c₁ = none)) ∧
          (∀ ζ ∈ Q, G₀ ζ = sheetFn lam h0 h1 c₀ ((cm1 : ℂ) + ζ ^ 2)) ∧
          (∀ ζ ∈ Q, G₁ ζ = sheetFn lam h0 h1 c₁ ((cm1 : ℂ) + ζ ^ 2)) := by
      intro tp htp G₀ G₁ hG₀_an hG₀_add hG₀_fe
      rcases tp with _ | bs
      · have hdich := eq_or_eq_neg_lam_sub_of_sq_eq (isOpen_puiseuxPosQuad δ)
          (isPreconnected_puiseuxPosQuad δ) hζ0 (hG₀_an.mono Set.inter_subset_left)
          ((analyticOnNhd_sheetFn h0 h1 none).comp
            (analyticOnNhd_const.add (analyticOnNhd_id.pow 2)) (hquad_dom none (by simp)))
          fun ζ hζ ↦ by
            rw [hG₀_fe ζ hζ, sheetFn_none, hZero_functional_eq h0 h1 _
              (by simpa [sheetDomain_none] using hquad_dom none (by simp) ζ hζ)]; simp; ring
        rcases hdich with h0_eq | h1_eq
        · exact ⟨none, some [], by simp, by simp,
            fun _ h ↦ False.elim (Option.some_ne_none _ h.symm),
            fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun ζ hζ ↦ h0_eq hζ, fun ζ hζ ↦ by
              have h0w := h0_eq hζ; dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply,
                id_eq] at h0w; rw [sheetFn_none] at h0w
              rw [sheetFn_some_nil, hOne_apply, ← h0w]; linear_combination hG₀_add ζ hζ.1⟩
        · exact ⟨some [], none, by simp, by simp,
            fun _ h ↦ False.elim (Option.some_ne_none _ h.symm),
            fun _ ↦ Or.inr ⟨rfl, rfl⟩, fun ζ hζ ↦ by
              have h1w := h1_eq hζ; dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply,
                id_eq] at h1w; rw [sheetFn_none] at h1w
              rw [sheetFn_some_nil, hOne_apply]; exact h1w, fun ζ hζ ↦ by
              have h1w := h1_eq hζ; dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply,
                id_eq] at h1w; rw [sheetFn_none] at h1w
              rw [sheetFn_none]; linear_combination hG₀_add ζ hζ.1 - h1w⟩
      · have hbs_len : bs.length ≤ m := by simpa using htp
        have hdich := eq_or_eq_neg_lam_sub_of_sq_eq (isOpen_puiseuxPosQuad δ)
          (isPreconnected_puiseuxPosQuad δ) hζ0 (hG₀_an.mono Set.inter_subset_left)
          ((analyticOnNhd_sheetFn h0 h1 (some (bs ++ [false]))).comp
            (analyticOnNhd_const.add (analyticOnNhd_id.pow 2))
            (hquad_dom (some (bs ++ [false])) (by simp; omega)))
          fun ζ hζ ↦ by
            rw [hG₀_fe ζ hζ]
            exact sheetFn_parent_eq h0 h1 bs false (hquad_dom _ (by simp; omega) ζ hζ)
        rcases hdich with h0_eq | h1_eq
        · exact ⟨some (bs ++ [false]), some (bs ++ [true]), by simp, by simp,
            fun bs' hbs' ↦ by cases hbs'; exact Or.inl ⟨rfl, rfl⟩,
            fun h ↦ False.elim (Option.some_ne_none _ h), fun ζ hζ ↦ h0_eq hζ, fun ζ hζ ↦ by
              have hsib := sheetFn_siblings_add h0 h1 bs ((cm1 : ℂ) + ζ ^ 2)
              have hadd := hG₀_add ζ hζ.1; have h0w := h0_eq hζ
              dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply, id_eq] at h0w
              linear_combination hadd - hsib - h0w⟩
        · exact ⟨some (bs ++ [true]), some (bs ++ [false]), by simp, by simp,
            fun bs' hbs' ↦ by cases hbs'; exact Or.inr ⟨rfl, rfl⟩,
            fun h ↦ False.elim (Option.some_ne_none _ h), fun ζ hζ ↦ by
              have hsib := sheetFn_siblings_add h0 h1 bs ((cm1 : ℂ) + ζ ^ 2)
              have h1w := h1_eq hζ
              dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply, id_eq] at h1w
              linear_combination h1w - hsib, fun ζ hζ ↦ by
              have hadd := hG₀_add ζ hζ.1; have h1w := h1_eq hζ
              dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply, id_eq] at h1w
              linear_combination hadd - h1w⟩
    have hchildren : ∀ p ∈ Lm, ∃ q₀ q₁ : PuiseuxSheetPair lam h0 h1 (m + 1) δ,
        (p.tagA = none → (q₀.tagA = none ∧ q₁.tagA = some []) ∨
          (q₀.tagA = some [] ∧ q₁.tagA = none)) ∧
        (∀ bs : List Bool, p.tagA = some bs →
          (q₀.tagA = some (bs ++ [false]) ∧ q₁.tagA = some (bs ++ [true])) ∨
          (q₀.tagA = some (bs ++ [true]) ∧ q₁.tagA = some (bs ++ [false]))) ∧
        (∀ bs : List Bool, p.tagB = some bs →
          (q₀.tagB = some (bs ++ [false]) ∧ q₁.tagB = some (bs ++ [true])) ∨
          (q₀.tagB = some (bs ++ [true]) ∧ q₁.tagB = some (bs ++ [false]))) := by
      intro p hp
      obtain ⟨S, hS_an, hS_sq, _⟩ := hsplit_all p hp
      let G₀ : ℂ → ℂ := fun ζ ↦ S ζ - (lam : ℂ) / 2
      let G₁ : ℂ → ℂ := fun ζ ↦ -S ζ - (lam : ℂ) / 2
      have hG₀_an : AnalyticOnNhd ℂ G₀ (Metric.ball (0 : ℂ) δ) := hS_an.sub analyticOnNhd_const
      have hG₁_an : AnalyticOnNhd ℂ G₁ (Metric.ball (0 : ℂ) δ) :=
        hS_an.neg.sub analyticOnNhd_const
      have hS0_im : (S 0).im ≠ 0 := by
        have h0_sq : S 0 ^ 2 = p.fn 0 + (lam : ℂ) ^ 2 / 4 := by
          simpa using hS_sq 0 (Metric.mem_ball_self hδ_pos)
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos <;> intro hS_im
        · obtain ⟨hre, _⟩ := p.val_zero_im.2 rfl
          have hre_sq : (S 0 ^ 2).re = (S 0).re ^ 2 := by
            rw [sq, Complex.mul_re, hS_im, mul_zero, sub_zero, sq]
          rw [h0_sq] at hre_sq; linarith [sq_nonneg (S 0).re]
        · have him_sq : (S 0 ^ 2).im = 0 := by
            rw [show S 0 = ((S 0).re : ℂ) from Complex.ext rfl hS_im, ← Complex.ofReal_pow,
              Complex.ofReal_im]
          have him_rhs : (p.fn 0 + (lam : ℂ) ^ 2 / 4).im = (p.fn 0).im := by
            rw [Complex.add_im,
              show (lam : ℂ) ^ 2 / 4 = ((lam ^ 2 / 4 : ℝ) : ℂ) by push_cast; rfl,
              Complex.ofReal_im, add_zero]
          exact p.val_zero_im.1 hm_pos (by rwa [h0_sq, him_rhs] at him_sq)
      have hlam_div2_im : ((lam : ℂ) / 2).im = 0 := by
        rw [show (lam : ℂ) / 2 = ((lam / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
      have hG0_im : (G₀ 0).im ≠ 0 := by
        dsimp [G₀]; rw [hlam_div2_im, sub_zero]; exact hS0_im
      have hG1_im : (G₁ 0).im ≠ 0 := by
        dsimp [G₁]; rw [hlam_div2_im, sub_zero]; exact neg_ne_zero.mpr hS0_im
      have him_ne : ∀ {z : ℂ}, z.im ≠ 0 → z + (lam : ℂ) ^ 2 / 4 ≠ 0 := fun him hz ↦ by
        have h := congrArg Complex.im hz
        rw [Complex.add_im, show (lam : ℂ) ^ 2 / 4 = ((lam ^ 2 / 4 : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_im, add_zero, Complex.zero_im] at h
        exact him h
      have hdepA_le : p.tagA.depth ≤ m := by
        rcases p.depA with ⟨_, h⟩ | ⟨_, h⟩
        · rw [h]; simp
        · exact h.le
      obtain ⟨cA₀, cA₁, hcA₀_dep, hcA₁_dep, hcA_bs, hcA_none, hcA₀_eq, hcA₁_eq⟩ :=
        hpair_child hdepA_le hG₀_an (G₁ := G₁) (fun _ _ ↦ by dsimp [G₀, G₁]; ring) fun ζ hζ ↦ by
          have h1' := hS_sq ζ hζ.1
          rw [hlam_sq_eq ζ, ← p.eqA ((sqrtLam : ℂ) * ζ) (hscale_quad hδ_le hζ)]
          dsimp [G₀]; linear_combination h1'
      obtain ⟨cB₀, cB₁, _, _, hcB_bs, _, hcB₀_eq, hcB₁_eq⟩ :=
        hpair_child p.depB.le (G₁ := fun ζ ↦ G₁ (-ζ))
          (hG₀_an.comp analyticOnNhd_id.neg fun ζ hζ ↦ by
            simpa [Metric.mem_ball, dist_zero_right] using hζ)
          (fun ζ _ ↦ by dsimp [G₀, G₁]; ring) fun ζ hζ ↦ by
            have h1' := hS_sq (-ζ) (by simpa [Metric.mem_ball, dist_zero_right] using hζ.1)
            rw [hlam_sq_eq ζ, ← p.eqB ((sqrtLam : ℂ) * ζ) (hscale_quad hδ_le hζ),
              show -((sqrtLam : ℂ) * ζ) = (sqrtLam : ℂ) * (-ζ) by ring]
            dsimp [G₀]; linear_combination h1'
      have hcA_lt : ∀ {c : SheetTag}, c.depth ≤ p.tagA.depth + 1 →
          (p.tagA = none → c = none ∨ c = some []) → c.depth < m + 1 := fun hc hn ↦ by
        rcases p.depA with ⟨rfl, h⟩ | ⟨_, h⟩
        · rcases hn h with rfl | rfl <;> simp
        · exact Nat.lt_succ_of_le (hc.trans (Nat.succ_le_of_lt h))
      obtain ⟨bsB, hbsB_eq⟩ := Option.isSome_iff_exists.mp p.tagB_isSome
      have hbsB_len : bsB.length = m := by
        have := p.depB; rwa [hbsB_eq, SheetTag.depth_some] at this
      let mkChild (b₀ b₁ : Bool)
          (hcB0 : ∀ ζ ∈ Q, G₀ (-ζ) = sheetFn lam h0 h1 (some (bsB ++ [b₀])) ((cm1 : ℂ) + ζ ^ 2))
          (hcB1 : ∀ ζ ∈ Q, G₁ (-ζ) = sheetFn lam h0 h1 (some (bsB ++ [b₁])) ((cm1 : ℂ) + ζ ^ 2)) :
          PuiseuxSheetPair lam h0 h1 (m + 1) δ × PuiseuxSheetPair lam h0 h1 (m + 1) δ :=
        ({ fn := G₀, an := hG₀_an, val_zero_ne := him_ne hG0_im,
           val_zero_im := ⟨fun _ ↦ hG0_im, fun h ↦ absurd h (Nat.succ_ne_zero m)⟩,
           tagA := cA₀, tagB := some (bsB ++ [b₀]),
           depA := Or.inr ⟨Nat.succ_pos m, hcA_lt hcA₀_dep fun h ↦
             (hcA_none h).elim (fun e ↦ Or.inl e.1) (fun e ↦ Or.inr e.1)⟩,
           depB := by simp [hbsB_len], tagB_isSome := rfl, eqA := hcA₀_eq, eqB := hcB0 },
         { fn := G₁, an := hG₁_an, val_zero_ne := him_ne hG1_im,
           val_zero_im := ⟨fun _ ↦ hG1_im, fun h ↦ absurd h (Nat.succ_ne_zero m)⟩,
           tagA := cA₁, tagB := some (bsB ++ [b₁]),
           depA := Or.inr ⟨Nat.succ_pos m, hcA_lt hcA₁_dep fun h ↦
             (hcA_none h).elim (fun e ↦ Or.inr e.2) (fun e ↦ Or.inl e.2)⟩,
           depB := by simp [hbsB_len], tagB_isSome := rfl, eqA := hcA₁_eq, eqB := hcB1 })
      rcases hcB_bs bsB hbsB_eq with ⟨hcB0, hcB1⟩ | ⟨hcB0, hcB1⟩
      · let qq := mkChild false true (hcB0 ▸ hcB₀_eq) (hcB1 ▸ hcB₁_eq)
        exact ⟨qq.1, qq.2, hcA_none, hcA_bs, fun bs hbs ↦ by
          rw [hbsB_eq, Option.some.injEq] at hbs; subst hbs; exact Or.inl ⟨rfl, rfl⟩⟩
      · let qq := mkChild true false (hcB0 ▸ hcB₀_eq) (hcB1 ▸ hcB₁_eq)
        exact ⟨qq.1, qq.2, hcA_none, hcA_bs, fun bs hbs ↦ by
          rw [hbsB_eq, Option.some.injEq] at hbs; subst hbs; exact Or.inr ⟨rfl, rfl⟩⟩
    let L' : List (PuiseuxSheetPair lam h0 h1 (m + 1) δ) :=
      Lm.attach.flatMap fun ⟨p, hp⟩ ↦ let h := hchildren p hp; [h.choose, h.choose_spec.choose]
    have hL'_of : ∀ p (hp : p ∈ Lm),
        (hchildren p hp).choose ∈ L' ∧ (hchildren p hp).choose_spec.choose ∈ L' :=
      fun p hp ↦ ⟨List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, by simp⟩,
        List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, by simp⟩⟩
    have hfindA_none : ∃ p ∈ Lm, p.tagA = none :=
      hLm_A none (by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hm, by simpa [SheetTag.depth_none] using hm⟩)
    refine ⟨δ, hδ_pos, L', fun t ht ↦ ?_, fun bs hbs ↦ ?_⟩
    · rcases ht with ⟨hm0, _⟩ | ⟨_, ht_lt⟩
      · exact absurd hm0 (Nat.succ_ne_zero m)
      rcases t with _ | bs
      · obtain ⟨p, hp, hnone⟩ := hfindA_none
        rcases (hchildren p hp).choose_spec.choose_spec.1 hnone with ⟨h0', _⟩ | ⟨_, h1'⟩
        · exact ⟨_, (hL'_of p hp).1, h0'⟩
        · exact ⟨_, (hL'_of p hp).2, h1'⟩
      · rcases Nat.eq_zero_or_pos bs.length with hbs0 | hbs_pos
        · obtain rfl : bs = [] := List.length_eq_zero_iff.mp hbs0
          obtain ⟨p, hp, hnone⟩ := hfindA_none
          rcases (hchildren p hp).choose_spec.choose_spec.1 hnone with ⟨_, h1'⟩ | ⟨h0', _⟩
          · exact ⟨_, (hL'_of p hp).2, h1'⟩
          · exact ⟨_, (hL'_of p hp).1, h0'⟩
        · have hbs_ne : bs ≠ [] := List.ne_nil_of_length_pos hbs_pos
          let bs' := bs.dropLast; let b := bs.getLast hbs_ne
          have hsnoc : bs' ++ [b] = bs := List.dropLast_concat_getLast hbs_ne
          have hlen_lt : bs'.length + 1 < m + 1 := by
            simpa [SheetTag.depth_some, ← hsnoc] using ht_lt
          obtain ⟨p, hp, htag⟩ := hLm_A (some bs') (Or.inr ⟨by omega, by simpa using by omega⟩)
          rcases (hchildren p hp).choose_spec.choose_spec.2.1 bs' htag with
            ⟨h0', h1'⟩ | ⟨h0', h1'⟩ <;> cases hb : b <;>
            [exact ⟨_, (hL'_of p hp).1, by rw [← hsnoc, hb, h0']⟩;
             exact ⟨_, (hL'_of p hp).2, by rw [← hsnoc, hb, h1']⟩;
             exact ⟨_, (hL'_of p hp).2, by rw [← hsnoc, hb, h1']⟩;
             exact ⟨_, (hL'_of p hp).1, by rw [← hsnoc, hb, h0']⟩]
    · have hbs_ne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
      let bs' := bs.dropLast; let b := bs.getLast hbs_ne
      have hsnoc : bs' ++ [b] = bs := List.dropLast_concat_getLast hbs_ne
      have hbs'_len : bs'.length = m := by
        have := congrArg List.length hsnoc; simp only [List.length_append, List.length_singleton]
          at this; omega
      obtain ⟨p, hp, htag⟩ := hLm_B bs' hbs'_len
      rcases (hchildren p hp).choose_spec.choose_spec.2.2 bs' htag with
        ⟨h0', h1'⟩ | ⟨h0', h1'⟩ <;> cases hb : b <;>
        [exact ⟨_, (hL'_of p hp).1, by rw [← hsnoc, hb, h0']⟩;
         exact ⟨_, (hL'_of p hp).2, by rw [← hsnoc, hb, h1']⟩;
         exact ⟨_, (hL'_of p hp).2, by rw [← hsnoc, hb, h1']⟩;
         exact ⟨_, (hL'_of p hp).1, by rw [← hsnoc, hb, h0']⟩]

private lemma puiseuxPair_monodromy {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {m : ℕ}
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρδ : ρ < δ ^ 2)
    (p : PuiseuxSheetPair lam h0 h1 m δ) :
    let cm : ℝ := rHat lam h0 h1 * lam ^ (-(m : ℤ))
    let w₀ : ℂ := (cm : ℂ) + (ρ : ℂ) * Complex.I
    have hwA : w₀ ∈ sheetDomain lam h0 h1 p.tagA :=
      slitRight_subset_sheetDomain h0 h1 p.tagA
        (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
    have hwB : w₀ ∈ sheetDomain lam h0 h1 p.tagB :=
      slitRight_subset_sheetDomain h0 h1 p.tagB
        (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
    IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 1)
      (sheetGerm lam h0 h1 p.tagA w₀ hwA) (sheetGerm lam h0 h1 p.tagB w₀ hwB) ∧
    IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 1)
      (sheetGerm lam h0 h1 p.tagB w₀ hwB) (sheetGerm lam h0 h1 p.tagA w₀ hwA) ∧
    IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 2)
      (sheetGerm lam h0 h1 p.tagA w₀ hwA) (sheetGerm lam h0 h1 p.tagA w₀ hwA) ∧
    IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 2)
      (sheetGerm lam h0 h1 p.tagB w₀ hwB) (sheetGerm lam h0 h1 p.tagB w₀ hwB) := by
  intro cm w₀ hwA hwB
  let w₁ : ℂ := (cm : ℂ) - (ρ : ℂ) * Complex.I
  let r : ℝ := δ ^ 2
  let s₁ : ℂ → ℂ := fun w ↦
    Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log ((cm : ℂ) - w))
  let s₂ : ℂ → ℂ := fun w ↦ -Complex.exp ((1 / 2 : ℂ) * Complex.log (w - (cm : ℂ)))
  have hs₁_sq : ∀ w ∈ slitRightBall cm r, s₁ w ^ 2 = w - (cm : ℂ) := fun w hw ↦ by
    dsimp only [s₁]; rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log ((cm : ℂ) - w)) =
        Complex.log ((cm : ℂ) - w) by push_cast; ring,
      Complex.exp_log (Complex.slitPlane_ne_zero hw.2)]; ring
  have hs₂_sq : ∀ w ∈ slitLeftBall cm r, s₂ w ^ 2 = w - (cm : ℂ) := fun w hw ↦ by
    dsimp only [s₂]; rw [neg_sq, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (w - (cm : ℂ))) =
        Complex.log (w - (cm : ℂ)) by push_cast; ring,
      Complex.exp_log (Complex.slitPlane_ne_zero hw.2)]
  have hs₁_maps : Set.MapsTo s₁ (slitRightBall cm r) (Metric.ball (0 : ℂ) δ) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [← norm_pow, hs₁_sq w hw]; simpa [Metric.mem_ball, dist_eq_norm, r] using hw.1
  have hs₂_maps : Set.MapsTo s₂ (slitLeftBall cm r) (Metric.ball (0 : ℂ) δ) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [← norm_pow, hs₂_sq w hw]; simpa [Metric.mem_ball, dist_eq_norm, r] using hw.1
  have hs₁_an : AnalyticOnNhd ℂ s₁ (slitRightBall cm r) := fun w hw ↦
    analyticAt_const.mul ((analyticAt_const.mul
      ((analyticAt_const.sub analyticAt_id).clog hw.2)).cexp)
  have hs₂_an : AnalyticOnNhd ℂ s₂ (slitLeftBall cm r) := fun w hw ↦
    ((analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).clog hw.2)).cexp).neg
  have hlog_neg_I : Complex.log (-((ρ : ℂ) * Complex.I)) =
      (Real.log ρ : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show -((ρ : ℂ) * Complex.I) = ((ρ : ℂ) * (-Complex.I)) by ring,
      Complex.log_ofReal_mul hρ (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I,
      Complex.ofReal_log hρ.le]; push_cast; ring
  have hlog_pos_I : Complex.log ((ρ : ℂ) * Complex.I) =
      (Real.log ρ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log_ofReal_mul hρ Complex.I_ne_zero, Complex.log_I, Complex.ofReal_log hρ.le]
    push_cast; ring
  have hexp_real_log : Complex.exp ((1 / 2 : ℂ) * (Real.log ρ : ℂ)) = (Real.sqrt ρ : ℂ) := by
    rw [show (1 / 2 : ℂ) * (Real.log ρ : ℂ) = (((1 / 2 : ℝ) * Real.log ρ : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hρ, mul_comm]
  have hI_exp : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; norm_cast; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hs₁_w1 : s₁ w₁ = s₂ w₁ := by
    dsimp only [s₁, s₂, w₁]
    rw [show (cm : ℂ) - ((cm : ℂ) - (ρ : ℂ) * Complex.I) = (ρ : ℂ) * Complex.I by ring,
      show (cm : ℂ) - (ρ : ℂ) * Complex.I - (cm : ℂ) = -((ρ : ℂ) * Complex.I) by ring,
      hlog_pos_I, hlog_neg_I, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub, hexp_real_log,
      show (1 / 2 : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show Complex.I * ((Real.sqrt ρ : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
        (Real.sqrt ρ : ℂ) * (Complex.I * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) by
        ring,
      show -((Real.sqrt ρ : ℂ) / Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
        (Real.sqrt ρ : ℂ) * (-Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I))) by
        rw [Complex.exp_neg]; ring]
    congr 1; nth_rw 1 [hI_exp]
    rw [show -(Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I))) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) *
          Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) by
        rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hw₀_norm : ‖w₀ - (cm : ℂ)‖ < r := by
    rw [show w₀ - (cm : ℂ) = (ρ : ℂ) * Complex.I by dsimp [w₀]; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_I, mul_one]; exact hρδ
  have hw₁_norm : ‖w₁ - (cm : ℂ)‖ < r := by
    rw [show w₁ - (cm : ℂ) = -((ρ : ℂ) * Complex.I) by dsimp [w₁]; ring, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_I, mul_one]; exact hρδ
  have hw₀_right : w₀ ∈ slitRightBall cm r :=
    mem_slitRightBall_iff.mpr ⟨hw₀_norm, Or.inr (by simp [w₀, hρ.ne'])⟩
  have hw₁_right : w₁ ∈ slitRightBall cm r :=
    mem_slitRightBall_iff.mpr ⟨hw₁_norm, Or.inr (by simp [w₁, hρ.ne'])⟩
  have hw₀_left : w₀ ∈ slitLeftBall cm r :=
    mem_slitLeftBall_iff.mpr ⟨hw₀_norm, Or.inr (by simp [w₀, hρ.ne'])⟩
  have hw₁_left : w₁ ∈ slitLeftBall cm r :=
    mem_slitLeftBall_iff.mpr ⟨hw₁_norm, Or.inr (by simp [w₁, hρ.ne'])⟩
  have hs₁_eq_s₂_nhds : s₁ =ᶠ[𝓝 w₁] s₂ := by
    have hs_sum_ne : s₁ w₁ + s₂ w₁ ≠ 0 := by
      rw [← hs₁_w1, ← two_mul]
      exact mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
    have hcont : ContinuousAt (fun w ↦ s₁ w + s₂ w) w₁ :=
      ((hs₁_an w₁ hw₁_right).continuousAt).add ((hs₂_an w₁ hw₁_left).continuousAt)
    filter_upwards [((isOpen_slitRightBall cm r).inter (isOpen_slitLeftBall cm r)).mem_nhds
      ⟨hw₁_right, hw₁_left⟩, hcont.eventually_ne hs_sum_ne] with w ⟨hwr, hwl⟩ hne
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hs₁_sq w hwr - hs₂_sq w hwl :
        (s₁ w - s₂ w) * (s₁ w + s₂ w) = 0)).resolve_right hne)
  have hpolar_posQuad : ∀ {z : ℂ} {mag θ : ℝ},
      0 < mag → 0 < θ → θ < Real.pi / 2 →
      z = (mag : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) → 0 < z.re ∧ 0 < z.im := by
    intro z mag θ hmag hθ0 hθpi hz
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    rw [hz, Complex.exp_mul_I]
    refine ⟨?_, ?_⟩ <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    · nlinarith [mul_pos hmag hcos]
    · nlinarith [mul_pos hmag hsin]
  have hquad_map : ∀ {w : ℂ}, w ∈ slitRightBall cm r ∩ {w : ℂ | 0 < w.im} →
      s₁ w ∈ puiseuxPosQuad δ := fun {w} hw ↦ by
    have him_neg : ((cm : ℂ) - w).im < 0 := by
      rw [Complex.sub_im, Complex.ofReal_im, zero_sub]; exact neg_lt_zero.mpr hw.2
    have harg_neg : Complex.arg ((cm : ℂ) - w) ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr him_neg⟩
    let θ := Real.pi / 2 + Complex.arg ((cm : ℂ) - w) / 2
    have hθ0 : 0 < θ := by dsimp only [θ]; linarith [harg_neg.1]
    have hθpi : θ < Real.pi / 2 := by dsimp only [θ]; linarith [harg_neg.2]
    refine ⟨hs₁_maps hw.1, hpolar_posQuad (Real.exp_pos (1 / 2 * Real.log ‖(cm : ℂ) - w‖))
      hθ0 hθpi ?_⟩
    dsimp only [s₁]; nth_rw 1 [hI_exp]
    rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext
    · simp [Complex.log_re]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.log_im,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]
      dsimp only [θ]; ring
  have hs₂_quad_map : ∀ {w : ℂ}, w ∈ slitLeftBall cm r ∩ {w : ℂ | 0 < w.im} →
      -s₂ w ∈ puiseuxPosQuad δ := fun {w} hw ↦ by
    have him_pos : 0 < (w - (cm : ℂ)).im := by simpa using hw.2
    have harg_pos : Complex.arg (w - (cm : ℂ)) ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le) (fun h ↦ by
        have := (Complex.arg_eq_zero_iff.mp h.symm).2; linarith),
       lt_of_le_of_ne (Complex.arg_le_pi _) (fun h ↦ by
        have := (Complex.arg_eq_pi_iff.mp h).2; linarith)⟩
    let θ := Complex.arg (w - (cm : ℂ)) / 2
    have hθ0 : 0 < θ := by dsimp only [θ]; linarith [harg_pos.1]
    have hθpi : θ < Real.pi / 2 := by dsimp only [θ]; linarith [harg_pos.2]
    refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hs₂_maps hw.1,
      hpolar_posQuad (Real.exp_pos (1 / 2 * Real.log ‖w - (cm : ℂ)‖)) hθ0 hθpi ?_⟩
    dsimp only [s₂]; rw [neg_neg, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext
    · simp [Complex.log_re]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.log_im,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]
      dsimp only [θ]; ring
  have hf_cont : ∀ (F : ℂ → ℂ) (t₀ t₁ : SheetTag),
      AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) δ) →
      (∀ ζ ∈ puiseuxPosQuad δ, F ζ = sheetFn lam h0 h1 t₀ ((cm : ℂ) + ζ ^ 2)) →
      (∀ ζ ∈ puiseuxPosQuad δ, F (-ζ) = sheetFn lam h0 h1 t₁ ((cm : ℂ) + ζ ^ 2)) →
      ∀ (ht₀ : w₀ ∈ sheetDomain lam h0 h1 t₀) (ht₁ : w₀ ∈ sheetDomain lam h0 h1 t₁),
        IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 1)
          (sheetGerm lam h0 h1 t₀ w₀ ht₀) (sheetGerm lam h0 h1 t₁ w₀ ht₁) := by
    intro F t₀ t₁ hF_an hF_A hF_B ht₀ ht₁
    have hFs₁_an : AnalyticOnNhd ℂ (F ∘ s₁) (slitRightBall cm r) := hF_an.comp hs₁_an hs₁_maps
    have hFs₂_an : AnalyticOnNhd ℂ (F ∘ s₂) (slitLeftBall cm r) := hF_an.comp hs₂_an hs₂_maps
    have hcont1 := isGermAnalyticContinuation_of_analyticOnNhd (isOpen_slitRightBall cm r) hFs₁_an
      (circleHalf1 (cm : ℂ) ρ) (circleHalf1_mem_slitRightBall hρ hρδ) hw₀_right hw₁_right
    have hcont2 := isGermAnalyticContinuation_of_analyticOnNhd (isOpen_slitLeftBall cm r) hFs₂_an
      (circleHalf2 (cm : ℂ) ρ) (circleHalf2_mem_slitLeftBall hρ hρδ) hw₁_left hw₀_left
    have hw₀_im : (0 : ℝ) < w₀.im := by simp [w₀, hρ]
    have hg0 : Complex.HolomorphicGermSpace.ofAnalyticAt (hFs₁_an w₀ hw₀_right) =
        sheetGerm lam h0 h1 t₀ w₀ ht₀ := by
      rw [sheetGerm_def, Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff]
      refine ⟨rfl, eventuallyEq_of_mem (((isOpen_slitRightBall cm r).inter
        (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
        ⟨hw₀_right, hw₀_im⟩) fun w hw ↦ ?_⟩
      dsimp only [Function.comp_def]; rw [hF_A (s₁ w) (hquad_map hw), hs₁_sq w hw.1]; ring_nf
    have hg1 : Complex.HolomorphicGermSpace.ofAnalyticAt (hFs₁_an w₁ hw₁_right) =
        Complex.HolomorphicGermSpace.ofAnalyticAt (hFs₂_an w₁ hw₁_left) := by
      rw [Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff]
      exact ⟨rfl, by filter_upwards [hs₁_eq_s₂_nhds] with w hw; simp [hw]⟩
    have hg2 : Complex.HolomorphicGermSpace.ofAnalyticAt (hFs₂_an w₀ hw₀_left) =
        sheetGerm lam h0 h1 t₁ w₀ ht₁ := by
      rw [sheetGerm_def, Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff]
      refine ⟨rfl, eventuallyEq_of_mem (((isOpen_slitLeftBall cm r).inter
        (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
        ⟨hw₀_left, hw₀_im⟩) fun w hw ↦ ?_⟩
      dsimp only [Function.comp_def]
      rw [show s₂ w = -(-s₂ w) by ring, hF_B (-s₂ w) (hs₂_quad_map hw), neg_sq, hs₂_sq w hw.1]
      ring_nf
    rw [hg0, hg1] at hcont1; rw [hg2] at hcont2
    rw [← circleHalf1_trans_circleHalf2]
    exact isGermAnalyticContinuation_trans hcont1 hcont2
  have hAB : IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 1)
      (sheetGerm lam h0 h1 p.tagA w₀ hwA) (sheetGerm lam h0 h1 p.tagB w₀ hwB) :=
    hf_cont p.fn p.tagA p.tagB p.an p.eqA p.eqB hwA hwB
  have hBA : IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 1)
      (sheetGerm lam h0 h1 p.tagB w₀ hwB) (sheetGerm lam h0 h1 p.tagA w₀ hwA) :=
    hf_cont (fun ζ ↦ p.fn (-ζ)) p.tagB p.tagA
      (p.an.comp analyticOnNhd_id.neg fun ζ hζ ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hζ)
      p.eqB (fun ζ hζ ↦ by simpa only [neg_neg] using p.eqA ζ hζ) hwB hwA
  exact ⟨hAB, hBA, isGermAnalyticContinuation_circleLoop_two_of_one hAB hBA,
    isGermAnalyticContinuation_circleLoop_two_of_one hBA hAB⟩

/-- Every sheet germ `sheetGerm lam h0 h1 t w hw` lies in the connected component of
`branchedSurfaceRoot lam h0 h1` in `Complex.HolomorphicGermSpace ℂ` (`HalburdKLM.tex:675-897`). -/
theorem mem_connectedComponent_sheetGerm {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (t : SheetTag) {w : ℂ} (hw : w ∈ sheetDomain lam h0 h1 t) :
    sheetGerm lam h0 h1 t w hw ∈ connectedComponent (branchedSurfaceRoot lam h0 h1) := by
  have hstep : ∀ {k : ℕ} {δ : ℝ} {s : SheetTag} {p : PuiseuxSheetPair lam h0 h1 k δ}
      (hδ : 0 < δ) (hpB : p.tagB = s),
      sheetGerm lam h0 h1 p.tagA 0 (zero_mem_sheetDomain h0 h1 _) ∈
        connectedComponent (branchedSurfaceRoot lam h0 h1) →
      sheetGerm lam h0 h1 s 0 (zero_mem_sheetDomain h0 h1 s) ∈
        connectedComponent (branchedSurfaceRoot lam h0 h1) := by
    intro k δ s p hδ hpB hmemA
    let ρ := δ ^ 2 / 2
    have hρ : 0 < ρ := half_pos (sq_pos_of_pos hδ)
    obtain ⟨⟨Γ, _⟩, _, _, _⟩ := puiseuxPair_monodromy h0 h1 hδ hρ
      (half_lt_self (sq_pos_of_pos hδ)) p
    let cm : ℝ := rHat lam h0 h1 * lam ^ (-(k : ℤ))
    let w₀ : ℂ := (cm : ℂ) + (ρ : ℂ) * Complex.I
    have hw₀_im : w₀.im ≠ 0 := by
      have : w₀.im = ρ := by simp [w₀]
      rw [this]; exact hρ.ne'
    have hwA : w₀ ∈ sheetDomain lam h0 h1 p.tagA :=
      slitRight_subset_sheetDomain h0 h1 _ (mem_slitRight_iff.mpr (Or.inl hw₀_im))
    have hwB : w₀ ∈ sheetDomain lam h0 h1 s :=
      slitRight_subset_sheetDomain h0 h1 _ (mem_slitRight_iff.mpr (Or.inl hw₀_im))
    have hj : Joined (sheetGerm lam h0 h1 p.tagA w₀ hwA) (sheetGerm lam h0 h1 s w₀ hwB) := by
      have h2' : sheetGerm lam h0 h1 p.tagB w₀
          (slitRight_subset_sheetDomain h0 h1 _ (mem_slitRight_iff.mpr (Or.inl hw₀_im))) =
          sheetGerm lam h0 h1 s w₀ hwB := by
        rw [sheetGerm_def, sheetGerm_def, Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff]
        exact ⟨rfl, by simp [hpB]⟩
      rw [← h2']; exact ⟨Γ⟩
    rw [← connectedComponent_eq_iff_mem, ← connectedComponent_sheetGerm h0 h1 s hwB,
      (connectedComponent_eq (pathComponent_subset_component _ hj)).symm,
      connectedComponent_sheetGerm h0 h1 p.tagA hwA, connectedComponent_eq_iff_mem]
    exact hmemA
  have hmem0 : ∀ k : ℕ, ∀ s : SheetTag, s.depth ≤ k →
      sheetGerm lam h0 h1 s 0 (zero_mem_sheetDomain h0 h1 s) ∈
        connectedComponent (branchedSurfaceRoot lam h0 h1) := by
    intro k; induction k with
    | zero =>
      intro s hs
      rcases s with _ | bs
      · rw [sheetGerm_none_zero]; exact mem_connectedComponent
      · obtain rfl : bs = [] := List.length_eq_zero_iff.mp (by simpa using hs)
        obtain ⟨δ, hδ, L, _, hLB⟩ := puiseux_inductive_pairs h0 h1 0
        obtain ⟨p, _, hpB⟩ := hLB [] rfl
        have hpA : p.tagA = none := by
          rcases p.depA with ⟨_, h⟩ | ⟨h1', _⟩
          · exact h
          · exact absurd h1' (by omega)
        refine hstep hδ hpB ?_
        have hroot : sheetGerm lam h0 h1 p.tagA 0 (zero_mem_sheetDomain h0 h1 _) =
            branchedSurfaceRoot lam h0 h1 := by
          rw [← sheetGerm_none_zero lam h0 h1, sheetGerm_def, sheetGerm_def,
            Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff]
          exact ⟨rfl, by simp [hpA]⟩
        rw [hroot]; exact mem_connectedComponent
    | succ k ih =>
      intro s hs
      rcases lt_or_eq_of_le hs with hlt | heq
      · exact ih s (Nat.lt_succ_iff.mp hlt)
      · rcases s with _ | bs
        · rw [sheetGerm_none_zero]; exact mem_connectedComponent
        · obtain ⟨δ, hδ, L, _, hLB⟩ := puiseux_inductive_pairs h0 h1 (k + 1)
          obtain ⟨p, _, hpB⟩ := hLB bs (by simpa using heq)
          have hdepA : p.tagA.depth ≤ k := by
            rcases p.depA with ⟨h0', _⟩ | ⟨_, hlt⟩
            · exact absurd h0' (Nat.succ_ne_zero k)
            · exact Nat.lt_succ_iff.mp hlt
          exact hstep hδ hpB (ih p.tagA hdepA)
  rw [← connectedComponent_eq_iff_mem, connectedComponent_sheetGerm h0 h1 t hw,
    connectedComponent_eq_iff_mem]
  exact hmem0 t.depth t le_rfl

/-- Infinite-sheetedness (`HalburdKLM.tex:675`): over every `w ∈ slitRight (rHat lam h0 h1)`,
the fiber `{x ∈ connectedComponent (branchedSurfaceRoot lam h0 h1) | x.proj = w}` is
infinite. -/
theorem branchedSurface_infinite_fiber {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ slitRight (rHat lam h0 h1)) :
    Set.Infinite {x ∈ connectedComponent (branchedSurfaceRoot lam h0 h1) | x.proj = w} := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : SheetTag ↦
      sheetGerm lam h0 h1 t w (slitRight_subset_sheetDomain h0 h1 t hw)) ?_ ?_
  · intro t₁ t₂ heq; exact sheetGerm_inj_on_tag h0 h1 _ _ heq
  · intro t
    exact ⟨mem_connectedComponent_sheetGerm h0 h1 t (slitRight_subset_sheetDomain h0 h1 t hw),
      sheetGerm_proj lam h0 h1 t w _⟩

private lemma sheetGerm_swap_congr {lam : ℝ} {h0 : 0 < lam} {h1 : lam < 1}
    {c₁ c₂ ρ : ℝ} (hc : c₁ = c₂) {t₁ t₁' t₂ t₂' : SheetTag} (ht1 : t₁ = t₁') (ht2 : t₂ = t₂')
    {w₁ w₂ : ℂ} (hw1_eq : w₁ = (c₁ : ℂ) + (ρ : ℂ) * Complex.I)
    (hw2_eq : w₂ = (c₂ : ℂ) + (ρ : ℂ) * Complex.I)
    {hw₁A : w₁ ∈ sheetDomain lam h0 h1 t₁} {hw₁B : w₁ ∈ sheetDomain lam h0 h1 t₂}
    {hw₂A : w₂ ∈ sheetDomain lam h0 h1 t₁'} {hw₂B : w₂ ∈ sheetDomain lam h0 h1 t₂'}
    (h : IsGermAnalyticContinuation (circleLoop (c₁ : ℂ) ρ 1)
        (sheetGerm lam h0 h1 t₁ w₁ hw₁A) (sheetGerm lam h0 h1 t₂ w₁ hw₁B) ∧
      IsGermAnalyticContinuation (circleLoop (c₁ : ℂ) ρ 1)
        (sheetGerm lam h0 h1 t₂ w₁ hw₁B) (sheetGerm lam h0 h1 t₁ w₁ hw₁A) ∧
      IsGermAnalyticContinuation (circleLoop (c₁ : ℂ) ρ 2)
        (sheetGerm lam h0 h1 t₁ w₁ hw₁A) (sheetGerm lam h0 h1 t₁ w₁ hw₁A) ∧
      IsGermAnalyticContinuation (circleLoop (c₁ : ℂ) ρ 2)
        (sheetGerm lam h0 h1 t₂ w₁ hw₁B) (sheetGerm lam h0 h1 t₂ w₁ hw₁B)) :
    IsGermAnalyticContinuation (circleLoop (c₂ : ℂ) ρ 1)
        (sheetGerm lam h0 h1 t₁' w₂ hw₂A) (sheetGerm lam h0 h1 t₂' w₂ hw₂B) ∧
      IsGermAnalyticContinuation (circleLoop (c₂ : ℂ) ρ 1)
        (sheetGerm lam h0 h1 t₂' w₂ hw₂B) (sheetGerm lam h0 h1 t₁' w₂ hw₂A) ∧
      IsGermAnalyticContinuation (circleLoop (c₂ : ℂ) ρ 2)
        (sheetGerm lam h0 h1 t₁' w₂ hw₂A) (sheetGerm lam h0 h1 t₁' w₂ hw₂A) ∧
      IsGermAnalyticContinuation (circleLoop (c₂ : ℂ) ρ 2)
        (sheetGerm lam h0 h1 t₂' w₂ hw₂B) (sheetGerm lam h0 h1 t₂' w₂ hw₂B) := by
  subst hc; subst ht1; subst ht2; subst hw1_eq; subst hw2_eq; exact h

/-- General `m`-th branch-point monodromy at `c_m = rHat * lam^(-m)` (`HalburdKLM.tex:897`):
there exists `r_m > 0` such that on any loop `circleLoop c_m ρ 1` (`0 < ρ < r_m`) around `c_m`,
a bijection `e` pairs the `2^m` prior sheets (`m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m`) with
the `2^m` new sheets of length `m`, swapping each pair on 1 turn and fixing all sheets on
2 turns. -/
theorem monodromy_general_step {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (m : ℕ) :
    let cm : ℝ := rHat lam h0 h1 * lam ^ (-(m : ℤ))
    ∃ rm > 0, ∃ e : {t : SheetTag // m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m} ≃
        {bs : List Bool // bs.length = m},
      ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ < rm →
        let w₀ : ℂ := (cm : ℂ) + (ρ : ℂ) * Complex.I
        ∀ s : {t : SheetTag // m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m},
          have hws : w₀ ∈ sheetDomain lam h0 h1 s.1 := slitRight_subset_sheetDomain h0 h1 s.1
            (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
          have hwe : w₀ ∈ sheetDomain lam h0 h1 (some (e s).1) :=
            slitRight_subset_sheetDomain h0 h1 (some (e s).1)
              (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
          IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 1)
            (sheetGerm lam h0 h1 s.1 w₀ hws) (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe) ∧
          IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 1)
            (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe) (sheetGerm lam h0 h1 s.1 w₀ hws) ∧
          IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 2)
            (sheetGerm lam h0 h1 s.1 w₀ hws) (sheetGerm lam h0 h1 s.1 w₀ hws) ∧
          IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 2)
            (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe)
            (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe) := by
  intro cm
  obtain ⟨δ, hδ, L, hLA, hLB⟩ := puiseux_inductive_pairs h0 h1 m
  let ρ0 : ℝ := δ ^ 2 / 2
  have hρ0 : 0 < ρ0 := half_pos (sq_pos_of_pos hδ)
  have hρ0δ : ρ0 < δ ^ 2 := half_lt_self (sq_pos_of_pos hδ)
  let w_ref : ℂ := (cm : ℂ) + (ρ0 : ℂ) * Complex.I
  have hw_ref : ∀ t : SheetTag, w_ref ∈ sheetDomain lam h0 h1 t := fun t ↦
    slitRight_subset_sheetDomain h0 h1 t
      (mem_slitRight_iff.mpr (Or.inl (by simp [w_ref, hρ0.ne'])))
  have hgerm_eq : ∀ {t₁ t₂ : SheetTag}, t₁ = t₂ →
      sheetGerm lam h0 h1 t₁ w_ref (hw_ref _) = sheetGerm lam h0 h1 t₂ w_ref (hw_ref _) := by
    intro t₁ t₂ ht; rw [sheetGerm_def, sheetGerm_def,
      Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff]; exact ⟨rfl, by simp [ht]⟩
  have hAB_uniq : ∀ p q : PuiseuxSheetPair lam h0 h1 m δ,
      p ∈ L → q ∈ L → p.tagA = q.tagA → p.tagB = q.tagB := by
    intro p q _ _ hA
    obtain ⟨hp1, _, _, _⟩ := puiseuxPair_monodromy h0 h1 hδ hρ0 hρ0δ p
    obtain ⟨hq1, _, _, _⟩ := puiseuxPair_monodromy h0 h1 hδ hρ0 hρ0δ q
    rw [hgerm_eq hA] at hp1
    exact sheetGerm_inj_on_tag h0 h1 _ _ (isGermAnalyticContinuation_unique hp1 hq1)
  have hBA_uniq : ∀ p q : PuiseuxSheetPair lam h0 h1 m δ,
      p ∈ L → q ∈ L → p.tagB = q.tagB → p.tagA = q.tagA := by
    intro p q _ _ hB
    obtain ⟨_, hp1, _, _⟩ := puiseuxPair_monodromy h0 h1 hδ hρ0 hρ0δ p
    obtain ⟨_, hq1, _, _⟩ := puiseuxPair_monodromy h0 h1 hδ hρ0 hρ0δ q
    rw [hgerm_eq hB] at hp1
    exact sheetGerm_inj_on_tag h0 h1 _ _ (isGermAnalyticContinuation_unique hp1 hq1)
  let toFun : {t : SheetTag // m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m} →
      {bs : List Bool // bs.length = m} := fun s ↦
    let p := (hLA s.1 s.2).choose
    ⟨p.tagB.get p.tagB_isSome, by
      have hpB := p.depB; obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp p.tagB_isSome
      simpa [hbs] using hpB⟩
  let invFun : {bs : List Bool // bs.length = m} →
      {t : SheetTag // m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m} := fun bs ↦
    let p := (hLB bs.1 bs.2).choose; ⟨p.tagA, p.depA⟩
  let he : {t : SheetTag // m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m} ≃
      {bs : List Bool // bs.length = m} :=
    { toFun := toFun, invFun := invFun,
      left_inv := fun s ↦ by
        ext1
        let q := (hLA s.1 s.2).choose; have hq := (hLA s.1 s.2).choose_spec
        let p := (hLB (toFun s).1 (toFun s).2).choose
        have hp := (hLB (toFun s).1 (toFun s).2).choose_spec
        exact (hBA_uniq p q hp.1 hq.1 (hp.2.trans (Option.some_get q.tagB_isSome))).trans hq.2
      right_inv := fun bs ↦ by
        ext1
        let p := (hLB bs.1 bs.2).choose; have hp := (hLB bs.1 bs.2).choose_spec
        let q := (hLA (invFun bs).1 (invFun bs).2).choose
        have hq := (hLA (invFun bs).1 (invFun bs).2).choose_spec
        rw [← Option.some_inj, Option.some_get, hAB_uniq q p hq.1 hp.1 hq.2, hp.2] }
  refine ⟨δ ^ 2, sq_pos_of_pos hδ, he, fun {ρ} hρ hρδ s ↦ ?_⟩
  let p := (hLA s.1 s.2).choose
  exact sheetGerm_swap_congr rfl (hLA s.1 s.2).choose_spec.2
    (Option.some_get p.tagB_isSome).symm rfl rfl (puiseuxPair_monodromy h0 h1 hδ hρ hρδ p)

/-- Figure 1 (`Picture4.png`, `HalburdKLM.tex:727-765`): monodromy around `rHat` swaps
`none` (`h₀`) and `some []` (`h₁`) on 1 turn and fixes both on 2 turns. -/
theorem monodromy_fig1_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ r₀ > 0, ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ < r₀ →
      let c₀ : ℝ := rHat lam h0 h1
      let w₀ : ℂ := (c₀ : ℂ) + (ρ : ℂ) * Complex.I
      have hw0 : w₀ ∈ sheetDomain lam h0 h1 none := slitRight_subset_sheetDomain h0 h1 none
        (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
      have hw1 : w₀ ∈ sheetDomain lam h0 h1 (some []) := slitRight_subset_sheetDomain h0 h1
        (some []) (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
      IsGermAnalyticContinuation (circleLoop (c₀ : ℂ) ρ 1)
        (sheetGerm lam h0 h1 none w₀ hw0) (sheetGerm lam h0 h1 (some []) w₀ hw1) ∧
      IsGermAnalyticContinuation (circleLoop (c₀ : ℂ) ρ 1)
        (sheetGerm lam h0 h1 (some []) w₀ hw1) (sheetGerm lam h0 h1 none w₀ hw0) ∧
      IsGermAnalyticContinuation (circleLoop (c₀ : ℂ) ρ 2)
        (sheetGerm lam h0 h1 none w₀ hw0) (sheetGerm lam h0 h1 none w₀ hw0) ∧
      IsGermAnalyticContinuation (circleLoop (c₀ : ℂ) ρ 2)
        (sheetGerm lam h0 h1 (some []) w₀ hw1) (sheetGerm lam h0 h1 (some []) w₀ hw1) := by
  obtain ⟨r₀, hr₀, e, hstep⟩ := monodromy_general_step h0 h1 0
  refine ⟨r₀, hr₀, fun {ρ} hρ hρ0 ↦ ?_⟩
  let s : {t : SheetTag // 0 = 0 ∧ t = none ∨ 1 ≤ 0 ∧ t.depth < 0} := ⟨none, Or.inl ⟨rfl, rfl⟩⟩
  have hc0 : rHat lam h0 h1 * lam ^ (-(0 : ℤ)) = rHat lam h0 h1 := by simp
  exact sheetGerm_swap_congr hc0 rfl (congrArg some (List.length_eq_zero_iff.mp (e s).2))
    rfl rfl (hstep hρ hρ0 s)

/-- Figure 2 (`Picture5.png`, `HalburdKLM.tex:771-815`): monodromy around `rHat / lam` partitions
the 4 sheets `{h₀, h₁, h₁₀, h₁₁}` into two 2-cycles swapped on 1 turn and fixed on 2 turns. -/
theorem monodromy_fig2_rHat_div_lam {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ r₁ > 0, ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ < r₁ →
      let c₁ : ℝ := rHat lam h0 h1 / lam
      let w₀ : ℂ := (c₁ : ℂ) + (ρ : ℂ) * Complex.I
      let swap (t₁ t₂ : SheetTag) : Prop :=
        have hw1 : w₀ ∈ sheetDomain lam h0 h1 t₁ := slitRight_subset_sheetDomain h0 h1 t₁
          (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
        have hw2 : w₀ ∈ sheetDomain lam h0 h1 t₂ := slitRight_subset_sheetDomain h0 h1 t₂
          (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
        IsGermAnalyticContinuation (circleLoop (c₁ : ℂ) ρ 1)
          (sheetGerm lam h0 h1 t₁ w₀ hw1) (sheetGerm lam h0 h1 t₂ w₀ hw2) ∧
        IsGermAnalyticContinuation (circleLoop (c₁ : ℂ) ρ 1)
          (sheetGerm lam h0 h1 t₂ w₀ hw2) (sheetGerm lam h0 h1 t₁ w₀ hw1) ∧
        IsGermAnalyticContinuation (circleLoop (c₁ : ℂ) ρ 2)
          (sheetGerm lam h0 h1 t₁ w₀ hw1) (sheetGerm lam h0 h1 t₁ w₀ hw1) ∧
        IsGermAnalyticContinuation (circleLoop (c₁ : ℂ) ρ 2)
          (sheetGerm lam h0 h1 t₂ w₀ hw2) (sheetGerm lam h0 h1 t₂ w₀ hw2)
      (swap none (some [false]) ∧ swap (some []) (some [true])) ∨
        (swap none (some [true]) ∧ swap (some []) (some [false])) := by
  obtain ⟨r₁, hr₁, e, hstep⟩ := monodromy_general_step h0 h1 1
  refine ⟨r₁, hr₁, fun {ρ} hρ hρ1 ↦ ?_⟩
  let s₀ : {t : SheetTag // 1 = 0 ∧ t = none ∨ 1 ≤ 1 ∧ t.depth < 1} :=
    ⟨none, Or.inr ⟨le_rfl, by simp⟩⟩
  let s₁ : {t : SheetTag // 1 = 0 ∧ t = none ∨ 1 ≤ 1 ∧ t.depth < 1} :=
    ⟨some [], Or.inr ⟨le_rfl, by simp⟩⟩
  have hne : (e s₀).1 ≠ (e s₁).1 := fun heq ↦ by
    have := congrArg Subtype.val (e.injective (Subtype.ext heq))
    simp [s₀, s₁] at this
  have hc1 : rHat lam h0 h1 * lam ^ (-(1 : ℤ)) = rHat lam h0 h1 / lam := by simp [div_eq_mul_inv]
  have hsingle : ∀ l : List Bool, l.length = 1 → l = [false] ∨ l = [true] := by
    rintro (_ | ⟨b, _ | _⟩) hl
    · simp at hl
    · cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
    · simp at hl
  rcases hsingle (e s₀).1 (e s₀).2 with he0 | he0 <;>
    rcases hsingle (e s₁).1 (e s₁).2 with he1 | he1
  · exact absurd (he0.trans he1.symm) hne
  · exact Or.inl
      ⟨sheetGerm_swap_congr hc1 rfl (congrArg some he0) rfl rfl (hstep hρ hρ1 s₀),
       sheetGerm_swap_congr hc1 rfl (congrArg some he1) rfl rfl (hstep hρ hρ1 s₁)⟩
  · exact Or.inr
      ⟨sheetGerm_swap_congr hc1 rfl (congrArg some he0) rfl rfl (hstep hρ hρ1 s₀),
       sheetGerm_swap_congr hc1 rfl (congrArg some he1) rfl rfl (hstep hρ hρ1 s₁)⟩
  · exact absurd (he0.trans he1.symm) hne

/-- Figure 3 (`Picture6.png`, `HalburdKLM.tex:846-867`): monodromy around `rHat / lam^2` swaps
every depth-`< 2` sheet `{h₀, h₁, h₁₀, h₁₁}` with a unique depth-`2` sheet
`{h₁₀₀, h₁₀₁, h₁₁₀, h₁₁₁}` on 1 turn and fixes all 8 sheets on 2 turns. -/
theorem monodromy_fig3_rHat_div_lam_sq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ r₂ > 0, ∃ e : {t : SheetTag // t.depth < 2} ≃ {bs : List Bool // bs.length = 2},
      ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ < r₂ →
        let c₂ : ℝ := rHat lam h0 h1 / lam ^ 2
        let w₀ : ℂ := (c₂ : ℂ) + (ρ : ℂ) * Complex.I
        ∀ s : {t : SheetTag // t.depth < 2},
          have hws : w₀ ∈ sheetDomain lam h0 h1 s.1 := slitRight_subset_sheetDomain h0 h1 s.1
            (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
          have hwe : w₀ ∈ sheetDomain lam h0 h1 (some (e s).1) :=
            slitRight_subset_sheetDomain h0 h1 (some (e s).1)
              (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
          IsGermAnalyticContinuation (circleLoop (c₂ : ℂ) ρ 1)
            (sheetGerm lam h0 h1 s.1 w₀ hws) (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe) ∧
          IsGermAnalyticContinuation (circleLoop (c₂ : ℂ) ρ 1)
            (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe) (sheetGerm lam h0 h1 s.1 w₀ hws) ∧
          IsGermAnalyticContinuation (circleLoop (c₂ : ℂ) ρ 2)
            (sheetGerm lam h0 h1 s.1 w₀ hws) (sheetGerm lam h0 h1 s.1 w₀ hws) ∧
          IsGermAnalyticContinuation (circleLoop (c₂ : ℂ) ρ 2)
            (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe)
            (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe) := by
  obtain ⟨r₂, hr₂, e₀, hstep⟩ := monodromy_general_step h0 h1 2
  let eqv : {t : SheetTag // t.depth < 2} ≃
      {t : SheetTag // 2 = 0 ∧ t = none ∨ 1 ≤ 2 ∧ t.depth < 2} :=
    { toFun := fun s ↦ ⟨s.1, Or.inr ⟨by decide, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, by
        rcases s.2 with ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · exact h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨r₂, hr₂, eqv.trans e₀, fun {ρ} hρ hρ2 s ↦ ?_⟩
  have hc2 : rHat lam h0 h1 * lam ^ (-(2 : ℤ)) = rHat lam h0 h1 / lam ^ 2 := by
    simp [div_eq_mul_inv, zpow_neg]
  exact sheetGerm_swap_congr hc2 rfl rfl rfl rfl (hstep hρ hρ2 (eqv s))

end MonodromyFigs123

section Sec7Summary

/-- Combined Section 7 theorem (`HalburdKLM.tex:559-908`) for `y(z + 1) = lam * y(z) + y(z)^2`
with `0 < lam < 1`: right-strip existence/uniqueness, power series `gSeries lam (-1)` with
finite positive convergence radius `rHat`, Claim 1 singularity at `rHat`, pre-image formula
and `w ^ N` uniqueness, Claim 2 across-cut analyticity and branch set, Claim 3 disjointness
of `h₀` and `h₁`, Claim 4 non-branching at `0`, infinite-sheetedness over `ℂ`, and Figures 1–3
monodromy around `rHat`, `rHat / lam`, `rHat / lam^2`, and `rHat * lam^(-m)`. -/
theorem sec7_auto_lambdasmall_riemann_surface {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    0 < rHat lam h0 h1 ∧ rHat lam h0 h1 ≤ 1 ∧
      (∀ t : SheetTag, ∀ {w : ℂ} (hw : w ∈ sheetDomain lam h0 h1 t),
        sheetGerm lam h0 h1 t w hw ∈ connectedComponent (branchedSurfaceRoot lam h0 h1)) ∧
      (∀ {w : ℂ}, w ∈ slitRight (rHat lam h0 h1) →
        Set.Infinite {x ∈ connectedComponent (branchedSurfaceRoot lam h0 h1) | x.proj = w}) ∧
      (∀ m : ℕ, ∃ rm > 0,
        ∃ e : {t : SheetTag // m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m} ≃
          {bs : List Bool // bs.length = m},
        ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ < rm →
          let cm : ℝ := rHat lam h0 h1 * lam ^ (-(m : ℤ))
          let w₀ : ℂ := (cm : ℂ) + (ρ : ℂ) * Complex.I
          ∀ s : {t : SheetTag // m = 0 ∧ t = none ∨ 1 ≤ m ∧ t.depth < m},
            have hws : w₀ ∈ sheetDomain lam h0 h1 s.1 := slitRight_subset_sheetDomain h0 h1 s.1
              (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
            have hwe : w₀ ∈ sheetDomain lam h0 h1 (some (e s).1) :=
              slitRight_subset_sheetDomain h0 h1 (some (e s).1)
                (mem_slitRight_iff.mpr (Or.inl (by simp [w₀, hρ.ne'])))
            IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 1)
              (sheetGerm lam h0 h1 s.1 w₀ hws) (sheetGerm lam h0 h1 (some (e s).1) w₀ hwe) ∧
            IsGermAnalyticContinuation (circleLoop (cm : ℂ) ρ 2)
              (sheetGerm lam h0 h1 s.1 w₀ hws) (sheetGerm lam h0 h1 s.1 w₀ hws)) := by
  refine ⟨rHat_pos h0 h1, rHat_le_one h0 h1,
    fun t _ hw ↦ mem_connectedComponent_sheetGerm h0 h1 t hw,
    fun hw ↦ branchedSurface_infinite_fiber h0 h1 hw, fun m ↦ ?_⟩
  obtain ⟨rm, hrm, e, hstep⟩ := monodromy_general_step h0 h1 m
  exact ⟨rm, hrm, e, fun {ρ} hρ hρm s ↦
    ⟨(hstep hρ hρm s).1, (hstep hρ hρm s).2.2.1⟩⟩

end Sec7Summary

end Papers.arxiv_2502_03955
