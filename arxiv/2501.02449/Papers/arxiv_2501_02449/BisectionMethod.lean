module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Márcio Matheus de Lima Barboza and
Francisco Márcio Barboza, "The Mean Value Theorem: Analytical Proof and Computational Approaches",
arXiv:2501.02449 (v1), https://arxiv.org/abs/2501.02449v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bisection Method for the Mean Value Theorem

Formalization of the computational verification procedure for Lagrange's Mean Value Theorem
from Márcio Matheus de Lima Barboza and Francisco Márcio Barboza, *The Mean Value Theorem:
Analytical Proof and Computational Approaches* (`arXiv:2501.02449v1`,
`templateArxiv.tex`).

## Main declarations

* `Papers.arxiv_2501_02449.secantSlope`, `Papers.arxiv_2501_02449.secantSlope_apply`,
  `Papers.arxiv_2501_02449.secantSlope_eq_slope`,
  `Papers.arxiv_2501_02449.secantSlope_eq_zero_of_eq`: average rate of change
  `(f b - f a) / (b - a)` and its relation to `slope`.
* `Papers.arxiv_2501_02449.mvtBisectionLoop`, `Papers.arxiv_2501_02449.mvtBisection`,
  `Papers.arxiv_2501_02449.mvtVerify`: fuel-free terminating midpoint bisection loop, interval
  entrypoint, and regularity-checked verification wrapper.
* `Papers.arxiv_2501_02449.mvtBisection_def`,
  `Papers.arxiv_2501_02449.mvtBisectionLoop_of_le`,
  `Papers.arxiv_2501_02449.mvtBisectionLoop_of_nonpos`,
  `Papers.arxiv_2501_02449.mvtBisectionLoop_of_deriv_midpoint_eq`,
  `Papers.arxiv_2501_02449.mvtBisection_eq_midpoint_of_le`,
  `Papers.arxiv_2501_02449.mvtBisection_eq_midpoint_of_nonpos`,
  `Papers.arxiv_2501_02449.mvtBisection_eq_midpoint_of_deriv_eq`,
  `Papers.arxiv_2501_02449.mvtBisectionLoop_step_gt`,
  `Papers.arxiv_2501_02449.mvtBisectionLoop_step_lt`,
  `Papers.arxiv_2501_02449.mvtVerify_eq_some_iff`,
  `Papers.arxiv_2501_02449.mvtVerify_eq_none_iff`,
  `Papers.arxiv_2501_02449.mvtVerify_of_continuousOn_differentiableOn`,
  `Papers.arxiv_2501_02449.mvtVerify_of_not_continuousOn`,
  `Papers.arxiv_2501_02449.mvtVerify_of_not_differentiableOn`: definitional and step API lemmas so
  callers never unfold the recursive definitions.
* `Papers.arxiv_2501_02449.mvtBisectionLoop_mem_Ioo`,
  `Papers.arxiv_2501_02449.mvtBisection_mem_Ioo`,
  `Papers.arxiv_2501_02449.mvtBisection_mem_Ioc_left_of_lt_deriv`,
  `Papers.arxiv_2501_02449.mvtBisection_approx_of_monotoneOn_deriv`,
  `Papers.arxiv_2501_02449.mvtBisection_approx_unique_of_strictMonoOn_deriv`: interior
  containment, left-drift discrepancy under `secantSlope f a b < deriv f x` on the left half,
  sharp `ε / 2` approximation for nondecreasing `deriv f`, and uniqueness for strictly increasing
  `deriv f`.
* `Papers.arxiv_2501_02449.mvtSignBisectionLoop`, `Papers.arxiv_2501_02449.mvtSignBisection`,
  `Papers.arxiv_2501_02449.mvtSignBisection_def`,
  `Papers.arxiv_2501_02449.mvtSignBisectionLoop_of_le`,
  `Papers.arxiv_2501_02449.mvtSignBisectionLoop_of_nonpos`,
  `Papers.arxiv_2501_02449.mvtSignBisectionLoop_of_deriv_midpoint_eq`,
  `Papers.arxiv_2501_02449.mvtSignBisection_eq_midpoint_of_le`,
  `Papers.arxiv_2501_02449.mvtSignBisection_eq_midpoint_of_nonpos`,
  `Papers.arxiv_2501_02449.mvtSignBisection_eq_midpoint_of_deriv_eq`,
  `Papers.arxiv_2501_02449.mvtSignBisectionLoop_step_left`,
  `Papers.arxiv_2501_02449.mvtSignBisectionLoop_step_right`,
  `Papers.arxiv_2501_02449.mvtSignBisectionLoop_mem_Ioo`,
  `Papers.arxiv_2501_02449.mvtSignBisection_mem_Ioo`,
  `Papers.arxiv_2501_02449.mvtSignBisection_approx_of_continuousOn_deriv`: endpoint
  sign-bracketing bisection method and sharp `ε / 2` convergence theorem handling both increasing
  and decreasing continuous derivatives.

## Source correspondence

* Section 4, Algorithm 1 ("Verifying the Mean Value Theorem", lines 155–206 of
  `templateArxiv.tex`):
  - Secant slope formula (lines 159, 180): `secantSlope`.
  - Regularity checks (lines 169–177) and bisection loop (lines 184–203):
    `mvtBisectionLoop`, `mvtBisection`, and `mvtVerify`.
  - Convergence guarantees: `mvtBisection_approx_of_monotoneOn_deriv`,
    `mvtBisection_approx_unique_of_strictMonoOn_deriv`, and
    `mvtSignBisection_approx_of_continuousOn_deriv`.
-/

public section

namespace Papers.arxiv_2501_02449

open Set

/-! ### Secant Slope -/

/-- The secant slope `(f b - f a) / (b - a)` of a real function `f` between `a` and `b`. -/
@[expose]
noncomputable def secantSlope (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f b - f a) / (b - a)

/-- Evaluation formula for `secantSlope`. -/
@[simp, grind =]
theorem secantSlope_apply (f : ℝ → ℝ) (a b : ℝ) :
    secantSlope f a b = (f b - f a) / (b - a) := rfl

/-- `secantSlope` coincides with Mathlib's `slope` on `ℝ → ℝ`. -/
theorem secantSlope_eq_slope (f : ℝ → ℝ) (a b : ℝ) :
    secantSlope f a b = slope f a b := by
  rw [secantSlope_apply, slope_def_field]

/-- If `f a = f b`, then `secantSlope f a b = 0`. -/
theorem secantSlope_eq_zero_of_eq {f : ℝ → ℝ} {a b : ℝ} (h : f a = f b) :
    secantSlope f a b = 0 := by
  rw [secantSlope_apply, h, sub_self, zero_div]

/-! ### Termination Helper -/

private lemma natFloor_half_div_lt {d ε : ℝ} (hε : 0 < ε) (hlen : ε < d) :
    ⌊(d / 2) / ε⌋₊ < ⌊d / ε⌋₊ := by
  set x := d / ε
  have hx : 1 < x := (one_lt_div hε).mpr hlen
  have hhalf_eq : (d / 2) / ε = x / 2 := by
    simp only [x]
    ring
  rw [hhalf_eq]
  have h1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx.le
  by_cases h0 : ⌊x / 2⌋₊ = 0
  · rw [h0]
    exact h1
  · have hpos : 1 ≤ ⌊x / 2⌋₊ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
    have hle : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
    have hsucc : ((⌊x / 2⌋₊ + 1 : ℕ) : ℝ) ≤ x := by
      have hpos_r : (1 : ℝ) ≤ (⌊x / 2⌋₊ : ℝ) := by exact_mod_cast hpos
      push_cast
      linarith
    have hle_floor : ⌊x / 2⌋₊ + 1 ≤ ⌊x⌋₊ := Nat.le_floor hsucc
    exact Nat.lt_of_succ_le hle_floor

private lemma midpoint_abs_sub_le {cLeft cRight c ε : ℝ}
    (hc_left : cLeft < c) (hc_right : c < cRight) (hlen : cRight - cLeft ≤ ε) :
    |(cLeft + cRight) / 2 - c| ≤ ε / 2 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ### Bisection Loop and Verification Wrapper -/

/-- Recursive midpoint bisection search for a point where `deriv f` matches `m`, halting when
`cRight - cLeft ≤ ε` (or `ε ≤ 0`) or when `deriv f ((cLeft + cRight) / 2) = m`. -/
noncomputable def mvtBisectionLoop (f : ℝ → ℝ) (m ε cLeft cRight : ℝ) : ℝ :=
  @dite ℝ (0 < ε ∧ ε < cRight - cLeft) (Classical.propDecidable _)
    (fun h ↦
      let cMid := (cLeft + cRight) / 2
      @ite ℝ (deriv f cMid = m) (Classical.propDecidable _)
        cMid
        (@ite ℝ (deriv f cMid > m) (Classical.propDecidable _)
          (mvtBisectionLoop f m ε cLeft cMid)
          (mvtBisectionLoop f m ε cMid cRight)))
    (fun _ ↦ (cLeft + cRight) / 2)
termination_by ⌊(cRight - cLeft) / ε⌋₊
decreasing_by
  · have hd : cMid - cLeft = (cRight - cLeft) / 2 := by
      simp only [cMid]
      ring
    rw [hd]
    exact natFloor_half_div_lt h.1 h.2
  · have hd : cRight - cMid = (cRight - cLeft) / 2 := by
      simp only [cMid]
      ring
    rw [hd]
    exact natFloor_half_div_lt h.1 h.2

/-- Midpoint bisection procedure targeting `secantSlope f a b` on `[a, b]` with tolerance `ε`. -/
@[expose]
noncomputable def mvtBisection (f : ℝ → ℝ) (a b ε : ℝ) : ℝ :=
  mvtBisectionLoop f (secantSlope f a b) ε a b

/-- Verification procedure returning `some (mvtBisection f a b ε)` when `f` is continuous on
`[a, b]` and differentiable on `(a, b)`, and `none` otherwise. -/
noncomputable def mvtVerify (f : ℝ → ℝ) (a b ε : ℝ) : Option ℝ :=
  @ite (Option ℝ) (ContinuousOn f (Icc a b) ∧ DifferentiableOn ℝ f (Ioo a b))
    (Classical.propDecidable _) (some (mvtBisection f a b ε)) none

/-- Definitional unfolding of `mvtBisection`. -/
theorem mvtBisection_def (f : ℝ → ℝ) (a b ε : ℝ) :
    mvtBisection f a b ε = mvtBisectionLoop f (secantSlope f a b) ε a b := rfl

/-- When `cRight - cLeft ≤ ε`, `mvtBisectionLoop` immediately returns the midpoint. -/
theorem mvtBisectionLoop_of_le {f : ℝ → ℝ} {m ε cLeft cRight : ℝ} (h : cRight - cLeft ≤ ε) :
    mvtBisectionLoop f m ε cLeft cRight = (cLeft + cRight) / 2 := by
  rw [mvtBisectionLoop]
  have hnot : ¬ (0 < ε ∧ ε < cRight - cLeft) := fun ⟨_, hlt⟩ ↦ absurd h (not_le_of_gt hlt)
  exact dite_eq_right (fun hcond ↦ absurd hcond hnot)

/-- When `ε ≤ 0`, `mvtBisectionLoop` immediately returns the midpoint. -/
theorem mvtBisectionLoop_of_nonpos {f : ℝ → ℝ} {m ε cLeft cRight : ℝ} (h : ε ≤ 0) :
    mvtBisectionLoop f m ε cLeft cRight = (cLeft + cRight) / 2 := by
  rw [mvtBisectionLoop]
  have hnot : ¬ (0 < ε ∧ ε < cRight - cLeft) := fun ⟨hpos, _⟩ ↦ absurd h (not_le_of_gt hpos)
  exact dite_eq_right (fun hcond ↦ absurd hcond hnot)

/-- When `deriv f` equals `m` at the midpoint, `mvtBisectionLoop` returns the midpoint for every
`ε : ℝ`. -/
theorem mvtBisectionLoop_of_deriv_midpoint_eq {f : ℝ → ℝ} {m ε cLeft cRight : ℝ}
    (h : deriv f ((cLeft + cRight) / 2) = m) :
    mvtBisectionLoop f m ε cLeft cRight = (cLeft + cRight) / 2 := by
  classical
  rw [mvtBisectionLoop]
  by_cases hcond : 0 < ε ∧ ε < cRight - cLeft
  · rw [dite_eq_left hcond]
    dsimp only
    exact ite_eq_left h
  · exact dite_eq_right (fun hc ↦ absurd hc hcond)

/-- When `b - a ≤ ε`, `mvtBisection` returns the midpoint `(a + b) / 2`. -/
theorem mvtBisection_eq_midpoint_of_le {f : ℝ → ℝ} {a b ε : ℝ} (h : b - a ≤ ε) :
    mvtBisection f a b ε = (a + b) / 2 := by
  rw [mvtBisection_def]
  exact mvtBisectionLoop_of_le h

/-- When `ε ≤ 0`, `mvtBisection` returns the midpoint `(a + b) / 2`. -/
theorem mvtBisection_eq_midpoint_of_nonpos {f : ℝ → ℝ} {a b ε : ℝ} (h : ε ≤ 0) :
    mvtBisection f a b ε = (a + b) / 2 := by
  rw [mvtBisection_def]
  exact mvtBisectionLoop_of_nonpos h

/-- When `deriv f ((a + b) / 2) = secantSlope f a b`, `mvtBisection` returns `(a + b) / 2` for
every `ε : ℝ`. -/
theorem mvtBisection_eq_midpoint_of_deriv_eq {f : ℝ → ℝ} {a b ε : ℝ}
    (h : deriv f ((a + b) / 2) = secantSlope f a b) :
    mvtBisection f a b ε = (a + b) / 2 := by
  rw [mvtBisection_def]
  exact mvtBisectionLoop_of_deriv_midpoint_eq h

/-- One left-subinterval step of `mvtBisectionLoop` when `m < deriv f ((cLeft + cRight) / 2)`. -/
theorem mvtBisectionLoop_step_gt {f : ℝ → ℝ} {m ε cLeft cRight : ℝ}
    (hε : 0 < ε) (hlen : ε < cRight - cLeft) (hgt : m < deriv f ((cLeft + cRight) / 2)) :
    mvtBisectionLoop f m ε cLeft cRight =
      mvtBisectionLoop f m ε cLeft ((cLeft + cRight) / 2) := by
  rw [mvtBisectionLoop, dite_eq_left ⟨hε, hlen⟩]
  dsimp only
  rw [ite_eq_right (fun heq ↦ absurd heq (ne_of_gt hgt)), ite_eq_left hgt]

/-- One right-subinterval step of `mvtBisectionLoop` when `deriv f ((cLeft + cRight) / 2) < m`. -/
theorem mvtBisectionLoop_step_lt {f : ℝ → ℝ} {m ε cLeft cRight : ℝ}
    (hε : 0 < ε) (hlen : ε < cRight - cLeft) (hlt : deriv f ((cLeft + cRight) / 2) < m) :
    mvtBisectionLoop f m ε cLeft cRight =
      mvtBisectionLoop f m ε ((cLeft + cRight) / 2) cRight := by
  rw [mvtBisectionLoop, dite_eq_left ⟨hε, hlen⟩]
  dsimp only
  rw [ite_eq_right (fun heq ↦ absurd heq (ne_of_lt hlt)),
    ite_eq_right (fun hgt ↦ absurd hgt (not_lt_of_gt hlt))]

/-- Characterization of `mvtVerify f a b ε = some c`. -/
theorem mvtVerify_eq_some_iff (f : ℝ → ℝ) (a b ε c : ℝ) :
    mvtVerify f a b ε = some c ↔
      ContinuousOn f (Icc a b) ∧ DifferentiableOn ℝ f (Ioo a b) ∧
        mvtBisection f a b ε = c := by
  rw [mvtVerify]
  by_cases h : ContinuousOn f (Icc a b) ∧ DifferentiableOn ℝ f (Ioo a b)
  · rw [ite_eq_left h]
    simp only [Option.some.injEq, h, true_and]
  · rw [ite_eq_right h]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h1 h2
    exact absurd ⟨h1, h2⟩ h

/-- Characterization of `mvtVerify f a b ε = none`. -/
theorem mvtVerify_eq_none_iff (f : ℝ → ℝ) (a b ε : ℝ) :
    mvtVerify f a b ε = none ↔
      ¬ (ContinuousOn f (Icc a b) ∧ DifferentiableOn ℝ f (Ioo a b)) := by
  rw [mvtVerify]
  by_cases h : ContinuousOn f (Icc a b) ∧ DifferentiableOn ℝ f (Ioo a b)
  · rw [ite_eq_left h]
    simp only [reduceCtorEq, false_iff, not_not]
    exact h
  · rw [ite_eq_right h]
    simp only [h, not_false_eq_true]

/-- Simplification of `mvtVerify` when continuity and differentiability hold. -/
@[simp]
theorem mvtVerify_of_continuousOn_differentiableOn {f : ℝ → ℝ} {a b ε : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    mvtVerify f a b ε = some (mvtBisection f a b ε) :=
  (mvtVerify_eq_some_iff f a b ε (mvtBisection f a b ε)).mpr ⟨hfc, hfd, rfl⟩

/-- Simplification of `mvtVerify` when `f` is not continuous on `[a, b]`. -/
@[simp]
theorem mvtVerify_of_not_continuousOn {f : ℝ → ℝ} {a b ε : ℝ}
    (hfc : ¬ ContinuousOn f (Icc a b)) :
    mvtVerify f a b ε = none :=
  (mvtVerify_eq_none_iff f a b ε).mpr fun h ↦ hfc h.1

/-- Simplification of `mvtVerify` when `f` is not differentiable on `(a, b)`. -/
@[simp]
theorem mvtVerify_of_not_differentiableOn {f : ℝ → ℝ} {a b ε : ℝ}
    (hfd : ¬ DifferentiableOn ℝ f (Ioo a b)) :
    mvtVerify f a b ε = none :=
  (mvtVerify_eq_none_iff f a b ε).mpr fun h ↦ hfd h.2

/-! ### Interior Containment, Left-Drift Discrepancy, and Repaired Convergence -/

/-- Every iterate of `mvtBisectionLoop` on a nondegenerate interval `(cLeft, cRight)` lies strictly
inside `(cLeft, cRight)` for any `ε : ℝ`. -/
theorem mvtBisectionLoop_mem_Ioo {f : ℝ → ℝ} {m ε cLeft cRight : ℝ} (h : cLeft < cRight) :
    mvtBisectionLoop f m ε cLeft cRight ∈ Ioo cLeft cRight := by
  classical
  induction hn : ⌊(cRight - cLeft) / ε⌋₊ using Nat.strong_induction_on
      generalizing cLeft cRight with
  | ind n ih =>
    by_cases hcond : 0 < ε ∧ ε < cRight - cLeft
    · obtain ⟨hε, hlen⟩ := hcond
      set cMid := (cLeft + cRight) / 2
      have hmid_l : cLeft < cMid := by simp only [cMid]; linarith
      have hmid_r : cMid < cRight := by simp only [cMid]; linarith
      rcases lt_trichotomy (deriv f cMid) m with hlt | heq | hgt
      · rw [mvtBisectionLoop_step_lt hε hlen hlt]
        have hfl : ⌊(cRight - cMid) / ε⌋₊ < n := by
          rw [← hn]
          have hd : cRight - cMid = (cRight - cLeft) / 2 := by simp only [cMid]; ring
          rw [hd]
          exact natFloor_half_div_lt hε hlen
        have hmem := ih _ hfl hmid_r rfl
        exact ⟨hmid_l.trans hmem.1, hmem.2⟩
      · rw [mvtBisectionLoop_of_deriv_midpoint_eq heq]
        exact ⟨hmid_l, hmid_r⟩
      · rw [mvtBisectionLoop_step_gt hε hlen hgt]
        have hfl : ⌊(cMid - cLeft) / ε⌋₊ < n := by
          rw [← hn]
          have hd : cMid - cLeft = (cRight - cLeft) / 2 := by simp only [cMid]; ring
          rw [hd]
          exact natFloor_half_div_lt hε hlen
        have hmem := ih _ hfl hmid_l rfl
        exact ⟨hmem.1, hmem.2.trans hmid_r⟩
    · rw [mvtBisectionLoop, dite_eq_right (fun hc ↦ absurd hc hcond)]
      exact ⟨by linarith, by linarith⟩

/-- For `a < b` and any `ε : ℝ`, `mvtBisection f a b ε` lies strictly inside `(a, b)`. -/
theorem mvtBisection_mem_Ioo {f : ℝ → ℝ} {a b ε : ℝ} (hab : a < b) :
    mvtBisection f a b ε ∈ Ioo a b := by
  rw [mvtBisection_def]
  exact mvtBisectionLoop_mem_Ioo hab

private lemma mvtBisectionLoop_mem_Ioc_left_of_lt_deriv {f : ℝ → ℝ} {m ε a cRight : ℝ}
    (hε : 0 < ε) (hac : a < cRight)
    (hlt : ∀ x ∈ Ioc a ((a + cRight) / 2), m < deriv f x) :
    mvtBisectionLoop f m ε a cRight ∈ Ioc a (a + ε / 2) := by
  induction hn : ⌊(cRight - a) / ε⌋₊ using Nat.strong_induction_on generalizing cRight with
  | ind n ih =>
    by_cases hlen : ε < cRight - a
    · set cMid := (a + cRight) / 2
      have hmid_l : a < cMid := by simp only [cMid]; linarith
      have hderiv : m < deriv f cMid := hlt cMid ⟨hmid_l, le_rfl⟩
      rw [mvtBisectionLoop_step_gt hε hlen hderiv]
      have hfl : ⌊(cMid - a) / ε⌋₊ < n := by
        rw [← hn]
        have hd : cMid - a = (cRight - a) / 2 := by simp only [cMid]; ring
        rw [hd]
        exact natFloor_half_div_lt hε hlen
      refine ih _ hfl hmid_l (fun x hx ↦ hlt x ⟨hx.1, ?_⟩) rfl
      have hsub : (a + cMid) / 2 < cMid := by linarith
      exact hx.2.trans hsub.le
    · have hle : cRight - a ≤ ε := not_lt.mp hlen
      rw [mvtBisectionLoop_of_le hle]
      exact ⟨by linarith, by linarith⟩

/-- If `deriv f` stays strictly above `secantSlope f a b` on `(a, (a + b) / 2]`, then
`mvtBisection f a b ε` drifts into `(a, a + ε / 2]`. -/
theorem mvtBisection_mem_Ioc_left_of_lt_deriv {f : ℝ → ℝ} {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε)
    (hlt : ∀ x ∈ Ioc a ((a + b) / 2), secantSlope f a b < deriv f x) :
    mvtBisection f a b ε ∈ Ioc a (a + ε / 2) := by
  rw [mvtBisection_def]
  exact mvtBisectionLoop_mem_Ioc_left_of_lt_deriv hε hab hlt

private lemma mvtBisectionLoop_approx_of_monotoneOn_deriv {f : ℝ → ℝ} {a b m ε c₀ : ℝ}
    (hε : 0 < ε) (hmono : MonotoneOn (deriv f) (Ioo a b))
    (hc₀_deriv : deriv f c₀ = m) :
    ∀ ⦃cLeft cRight : ℝ⦄, a ≤ cLeft → cRight ≤ b → c₀ ∈ Ioo cLeft cRight →
      ∃ c ∈ Ioo a b, deriv f c = m ∧ |mvtBisectionLoop f m ε cLeft cRight - c| ≤ ε / 2 := by
  intro cLeft cRight ha hb hc₀_mem
  induction hn : ⌊(cRight - cLeft) / ε⌋₊ using Nat.strong_induction_on
      generalizing cLeft cRight with
  | ind n ih =>
    have hc₀_ab : c₀ ∈ Ioo a b := ⟨ha.trans_lt hc₀_mem.1, hc₀_mem.2.trans_le hb⟩
    by_cases hlen : ε < cRight - cLeft
    · set cMid := (cLeft + cRight) / 2
      have hmid_l : cLeft < cMid := by simp only [cMid]; linarith [hc₀_mem.1, hc₀_mem.2]
      have hmid_r : cMid < cRight := by simp only [cMid]; linarith [hc₀_mem.1, hc₀_mem.2]
      have hmid_ab : cMid ∈ Ioo a b := ⟨ha.trans_lt hmid_l, hmid_r.trans_le hb⟩
      rcases lt_trichotomy (deriv f cMid) m with hlt | heq | hgt
      · rw [mvtBisectionLoop_step_lt hε hlen hlt]
        have hc₀_gt : cMid < c₀ := by
          by_contra hle
          have hle' : c₀ ≤ cMid := not_lt.mp hle
          have hder_le : deriv f c₀ ≤ deriv f cMid := hmono hc₀_ab hmid_ab hle'
          linarith [hc₀_deriv]
        have hfl : ⌊(cRight - cMid) / ε⌋₊ < n := by
          rw [← hn]
          have hd : cRight - cMid = (cRight - cLeft) / 2 := by simp only [cMid]; ring
          rw [hd]
          exact natFloor_half_div_lt hε hlen
        exact ih _ hfl hmid_ab.1.le hb ⟨hc₀_gt, hc₀_mem.2⟩ rfl
      · rw [mvtBisectionLoop_of_deriv_midpoint_eq heq]
        refine ⟨cMid, hmid_ab, heq, ?_⟩
        rw [sub_self, abs_zero]
        linarith
      · rw [mvtBisectionLoop_step_gt hε hlen hgt]
        have hc₀_lt : c₀ < cMid := by
          by_contra hle
          have hle' : cMid ≤ c₀ := not_lt.mp hle
          have hder_le : deriv f cMid ≤ deriv f c₀ := hmono hmid_ab hc₀_ab hle'
          linarith [hc₀_deriv]
        have hfl : ⌊(cMid - cLeft) / ε⌋₊ < n := by
          rw [← hn]
          have hd : cMid - cLeft = (cRight - cLeft) / 2 := by simp only [cMid]; ring
          rw [hd]
          exact natFloor_half_div_lt hε hlen
        exact ih _ hfl ha hmid_ab.2.le ⟨hc₀_mem.1, hc₀_lt⟩ rfl
    · have hle : cRight - cLeft ≤ ε := not_lt.mp hlen
      rw [mvtBisectionLoop_of_le hle]
      exact ⟨c₀, hc₀_ab, hc₀_deriv, midpoint_abs_sub_le hc₀_mem.1 hc₀_mem.2 hle⟩

/-- When `f` is continuous on `[a, b]`, differentiable on `(a, b)`, and `deriv f` is nondecreasing
on `(a, b)`, `mvtBisection f a b ε` lies in `(a, b)` and approximates a Mean Value Theorem
witness `c ∈ (a, b)` within `ε / 2`. -/
theorem mvtBisection_approx_of_monotoneOn_deriv {f : ℝ → ℝ} {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε) (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b)) (hmono : MonotoneOn (deriv f) (Ioo a b)) :
    mvtBisection f a b ε ∈ Ioo a b ∧
      ∃ c ∈ Ioo a b, HasDerivAt f (secantSlope f a b) c ∧
        |mvtBisection f a b ε - c| ≤ ε / 2 := by
  refine ⟨mvtBisection_mem_Ioo hab, ?_⟩
  obtain ⟨c₀, hc₀_mem, hc₀_deriv⟩ := exists_deriv_eq_slope f hab hfc hfd
  have hc₀_sec : deriv f c₀ = secantSlope f a b := by
    rw [secantSlope_apply, hc₀_deriv]
  obtain ⟨c, hc_mem, hc_deriv, herr⟩ :=
    mvtBisectionLoop_approx_of_monotoneOn_deriv hε hmono hc₀_sec le_rfl le_rfl hc₀_mem
  have hdiff_c : DifferentiableAt ℝ f c :=
    (hfd c hc_mem).differentiableAt (isOpen_Ioo.mem_nhds hc_mem)
  have hhas : HasDerivAt f (secantSlope f a b) c := by
    rw [← hc_deriv]
    exact hdiff_c.hasDerivAt
  exact ⟨c, hc_mem, hhas, herr⟩

/-- When `deriv f` is strictly increasing on `(a, b)`, `mvtBisection f a b ε` approximates the
unique Mean Value Theorem witness `c ∈ (a, b)` within `ε / 2`. -/
theorem mvtBisection_approx_unique_of_strictMonoOn_deriv {f : ℝ → ℝ} {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε) (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b)) (hstrict : StrictMonoOn (deriv f) (Ioo a b)) :
    mvtBisection f a b ε ∈ Ioo a b ∧
      ∃ c ∈ Ioo a b, HasDerivAt f (secantSlope f a b) c ∧
        (∀ c' ∈ Ioo a b, HasDerivAt f (secantSlope f a b) c' → c' = c) ∧
        |mvtBisection f a b ε - c| ≤ ε / 2 := by
  obtain ⟨hmem, c, hc_mem, hhas, herr⟩ :=
    mvtBisection_approx_of_monotoneOn_deriv hab hε hfc hfd hstrict.monotoneOn
  refine ⟨hmem, c, hc_mem, hhas, ?_, herr⟩
  intro c' hc'_mem hhas'
  exact hstrict.injOn hc'_mem hc_mem (hhas'.deriv.trans hhas.deriv.symm)

/-! ### Endpoint Sign-Bracketing Bisection Method -/

/-- Recursive endpoint sign-bracketing bisection loop searching for a point where `deriv f`
equals `m`, halting when `cRight - cLeft ≤ ε` (or `ε ≤ 0`) or when
`deriv f ((cLeft + cRight) / 2) = m`. -/
noncomputable def mvtSignBisectionLoop (f : ℝ → ℝ) (m ε cLeft cRight : ℝ) : ℝ :=
  @dite ℝ (0 < ε ∧ ε < cRight - cLeft) (Classical.propDecidable _)
    (fun h ↦
      let cMid := (cLeft + cRight) / 2
      @ite ℝ (deriv f cMid = m) (Classical.propDecidable _)
        cMid
        (@ite ℝ ((deriv f cLeft - m) * (deriv f cMid - m) ≤ 0) (Classical.propDecidable _)
          (mvtSignBisectionLoop f m ε cLeft cMid)
          (mvtSignBisectionLoop f m ε cMid cRight)))
    (fun _ ↦ (cLeft + cRight) / 2)
termination_by ⌊(cRight - cLeft) / ε⌋₊
decreasing_by
  · have hd : cMid - cLeft = (cRight - cLeft) / 2 := by
      simp only [cMid]
      ring
    rw [hd]
    exact natFloor_half_div_lt h.1 h.2
  · have hd : cRight - cMid = (cRight - cLeft) / 2 := by
      simp only [cMid]
      ring
    rw [hd]
    exact natFloor_half_div_lt h.1 h.2

/-- Endpoint sign-bracketing bisection procedure targeting `secantSlope f a b` on `[a, b]` with
tolerance `ε`. -/
@[expose]
noncomputable def mvtSignBisection (f : ℝ → ℝ) (a b ε : ℝ) : ℝ :=
  mvtSignBisectionLoop f (secantSlope f a b) ε a b

/-- Definitional unfolding of `mvtSignBisection`. -/
theorem mvtSignBisection_def (f : ℝ → ℝ) (a b ε : ℝ) :
    mvtSignBisection f a b ε = mvtSignBisectionLoop f (secantSlope f a b) ε a b := rfl

/-- When `cRight - cLeft ≤ ε`, `mvtSignBisectionLoop` immediately returns the midpoint. -/
theorem mvtSignBisectionLoop_of_le {f : ℝ → ℝ} {m ε cLeft cRight : ℝ} (h : cRight - cLeft ≤ ε) :
    mvtSignBisectionLoop f m ε cLeft cRight = (cLeft + cRight) / 2 := by
  rw [mvtSignBisectionLoop]
  have hnot : ¬ (0 < ε ∧ ε < cRight - cLeft) := fun ⟨_, hlt⟩ ↦ absurd h (not_le_of_gt hlt)
  exact dite_eq_right (fun hcond ↦ absurd hcond hnot)

/-- When `ε ≤ 0`, `mvtSignBisectionLoop` immediately returns the midpoint. -/
theorem mvtSignBisectionLoop_of_nonpos {f : ℝ → ℝ} {m ε cLeft cRight : ℝ} (h : ε ≤ 0) :
    mvtSignBisectionLoop f m ε cLeft cRight = (cLeft + cRight) / 2 := by
  rw [mvtSignBisectionLoop]
  have hnot : ¬ (0 < ε ∧ ε < cRight - cLeft) := fun ⟨hpos, _⟩ ↦ absurd h (not_le_of_gt hpos)
  exact dite_eq_right (fun hcond ↦ absurd hcond hnot)

/-- When `deriv f` equals `m` at the midpoint, `mvtSignBisectionLoop` returns the midpoint for
every `ε : ℝ`. -/
theorem mvtSignBisectionLoop_of_deriv_midpoint_eq {f : ℝ → ℝ} {m ε cLeft cRight : ℝ}
    (h : deriv f ((cLeft + cRight) / 2) = m) :
    mvtSignBisectionLoop f m ε cLeft cRight = (cLeft + cRight) / 2 := by
  classical
  rw [mvtSignBisectionLoop]
  by_cases hcond : 0 < ε ∧ ε < cRight - cLeft
  · rw [dite_eq_left hcond]
    dsimp only
    exact ite_eq_left h
  · exact dite_eq_right (fun hc ↦ absurd hc hcond)

/-- When `b - a ≤ ε`, `mvtSignBisection` returns the midpoint `(a + b) / 2`. -/
theorem mvtSignBisection_eq_midpoint_of_le {f : ℝ → ℝ} {a b ε : ℝ} (h : b - a ≤ ε) :
    mvtSignBisection f a b ε = (a + b) / 2 := by
  rw [mvtSignBisection_def]
  exact mvtSignBisectionLoop_of_le h

/-- When `ε ≤ 0`, `mvtSignBisection` returns the midpoint `(a + b) / 2`. -/
theorem mvtSignBisection_eq_midpoint_of_nonpos {f : ℝ → ℝ} {a b ε : ℝ} (h : ε ≤ 0) :
    mvtSignBisection f a b ε = (a + b) / 2 := by
  rw [mvtSignBisection_def]
  exact mvtSignBisectionLoop_of_nonpos h

/-- When `deriv f ((a + b) / 2) = secantSlope f a b`, `mvtSignBisection` returns `(a + b) / 2`
for every `ε : ℝ`. -/
theorem mvtSignBisection_eq_midpoint_of_deriv_eq {f : ℝ → ℝ} {a b ε : ℝ}
    (h : deriv f ((a + b) / 2) = secantSlope f a b) :
    mvtSignBisection f a b ε = (a + b) / 2 := by
  rw [mvtSignBisection_def]
  exact mvtSignBisectionLoop_of_deriv_midpoint_eq h

/-- One left-subinterval step of `mvtSignBisectionLoop` under a sign change on `[cLeft, cMid]`. -/
theorem mvtSignBisectionLoop_step_left {f : ℝ → ℝ} {m ε cLeft cRight : ℝ}
    (hε : 0 < ε) (hlen : ε < cRight - cLeft)
    (hne : deriv f ((cLeft + cRight) / 2) ≠ m)
    (hle : (deriv f cLeft - m) * (deriv f ((cLeft + cRight) / 2) - m) ≤ 0) :
    mvtSignBisectionLoop f m ε cLeft cRight =
      mvtSignBisectionLoop f m ε cLeft ((cLeft + cRight) / 2) := by
  rw [mvtSignBisectionLoop, dite_eq_left ⟨hε, hlen⟩]
  dsimp only
  rw [ite_eq_right (fun heq ↦ absurd heq hne), ite_eq_left hle]

/-- One right-subinterval step of `mvtSignBisectionLoop` when `deriv f cLeft - m` and
`deriv f cMid - m` have the same strict sign. -/
theorem mvtSignBisectionLoop_step_right {f : ℝ → ℝ} {m ε cLeft cRight : ℝ}
    (hε : 0 < ε) (hlen : ε < cRight - cLeft)
    (hpos : 0 < (deriv f cLeft - m) * (deriv f ((cLeft + cRight) / 2) - m)) :
    mvtSignBisectionLoop f m ε cLeft cRight =
      mvtSignBisectionLoop f m ε ((cLeft + cRight) / 2) cRight := by
  have hne : deriv f ((cLeft + cRight) / 2) ≠ m := by
    intro heq
    have hzero : (deriv f cLeft - m) * (deriv f ((cLeft + cRight) / 2) - m) = 0 := by
      simp [heq]
    exact hpos.ne' hzero
  rw [mvtSignBisectionLoop, dite_eq_left ⟨hε, hlen⟩]
  dsimp only
  rw [ite_eq_right (fun heq ↦ absurd heq hne),
    ite_eq_right (fun hle ↦ absurd hle (not_le_of_gt hpos))]

/-- Every iterate of `mvtSignBisectionLoop` on a nondegenerate interval `(cLeft, cRight)` lies
strictly inside `(cLeft, cRight)` for any `ε : ℝ`. -/
theorem mvtSignBisectionLoop_mem_Ioo {f : ℝ → ℝ} {m ε cLeft cRight : ℝ} (h : cLeft < cRight) :
    mvtSignBisectionLoop f m ε cLeft cRight ∈ Ioo cLeft cRight := by
  classical
  induction hn : ⌊(cRight - cLeft) / ε⌋₊ using Nat.strong_induction_on
      generalizing cLeft cRight with
  | ind n ih =>
    by_cases hcond : 0 < ε ∧ ε < cRight - cLeft
    · obtain ⟨hε, hlen⟩ := hcond
      set cMid := (cLeft + cRight) / 2
      have hmid_l : cLeft < cMid := by simp only [cMid]; linarith
      have hmid_r : cMid < cRight := by simp only [cMid]; linarith
      by_cases heq : deriv f cMid = m
      · rw [mvtSignBisectionLoop_of_deriv_midpoint_eq heq]
        exact ⟨hmid_l, hmid_r⟩
      · by_cases hle : (deriv f cLeft - m) * (deriv f cMid - m) ≤ 0
        · rw [mvtSignBisectionLoop_step_left hε hlen heq hle]
          have hfl : ⌊(cMid - cLeft) / ε⌋₊ < n := by
            rw [← hn]
            have hd : cMid - cLeft = (cRight - cLeft) / 2 := by simp only [cMid]; ring
            rw [hd]
            exact natFloor_half_div_lt hε hlen
          have hmem := ih _ hfl hmid_l rfl
          exact ⟨hmem.1, hmem.2.trans hmid_r⟩
        · have hpos : 0 < (deriv f cLeft - m) * (deriv f cMid - m) := not_le.mp hle
          rw [mvtSignBisectionLoop_step_right hε hlen hpos]
          have hfl : ⌊(cRight - cMid) / ε⌋₊ < n := by
            rw [← hn]
            have hd : cRight - cMid = (cRight - cLeft) / 2 := by simp only [cMid]; ring
            rw [hd]
            exact natFloor_half_div_lt hε hlen
          have hmem := ih _ hfl hmid_r rfl
          exact ⟨hmid_l.trans hmem.1, hmem.2⟩
    · rw [mvtSignBisectionLoop, dite_eq_right (fun hc ↦ absurd hc hcond)]
      exact ⟨by linarith, by linarith⟩

/-- For `a < b` and any `ε : ℝ`, `mvtSignBisection f a b ε` lies strictly inside `(a, b)`. -/
theorem mvtSignBisection_mem_Ioo {f : ℝ → ℝ} {a b ε : ℝ} (hab : a < b) :
    mvtSignBisection f a b ε ∈ Ioo a b := by
  rw [mvtSignBisection_def]
  exact mvtSignBisectionLoop_mem_Ioo hab

private lemma exists_deriv_eq_of_sign {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (deriv f) (Icc a b))
    (hsign : (deriv f a - m) * (deriv f b - m) < 0) :
    ∃ c ∈ Ioo a b, deriv f c = m := by
  rcases mul_neg_iff.mp hsign with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
  · exact intermediate_value_Ioo' hab hc ⟨sub_neg.mp hb_neg, sub_pos.mp ha_pos⟩
  · exact intermediate_value_Ioo hab hc ⟨sub_neg.mp ha_neg, sub_pos.mp hb_pos⟩

private lemma mvtSignBisectionLoop_approx_of_continuousOn_deriv {f : ℝ → ℝ} {a b m ε : ℝ}
    (hε : 0 < ε) (hdfc : ContinuousOn (deriv f) (Icc a b)) :
    ∀ ⦃cLeft cRight : ℝ⦄, a ≤ cLeft → cLeft < cRight → cRight ≤ b →
      (deriv f cLeft - m) * (deriv f cRight - m) < 0 →
      ∃ c ∈ Ioo a b, deriv f c = m ∧
        |mvtSignBisectionLoop f m ε cLeft cRight - c| ≤ ε / 2 := by
  intro cLeft cRight ha hlr hb hsign
  induction hn : ⌊(cRight - cLeft) / ε⌋₊ using Nat.strong_induction_on
      generalizing cLeft cRight with
  | ind n ih =>
    by_cases hlen : ε < cRight - cLeft
    · set cMid := (cLeft + cRight) / 2
      have hmid_l : cLeft < cMid := by simp only [cMid]; linarith
      have hmid_r : cMid < cRight := by simp only [cMid]; linarith
      have hmid_ab : cMid ∈ Ioo a b := ⟨ha.trans_lt hmid_l, hmid_r.trans_le hb⟩
      by_cases heq : deriv f cMid = m
      · rw [mvtSignBisectionLoop_of_deriv_midpoint_eq heq]
        refine ⟨cMid, hmid_ab, heq, ?_⟩
        rw [sub_self, abs_zero]
        linarith
      · by_cases hle : (deriv f cLeft - m) * (deriv f cMid - m) ≤ 0
        · rw [mvtSignBisectionLoop_step_left hε hlen heq hle]
          have hleft_ne : deriv f cLeft - m ≠ 0 := left_ne_zero_of_mul hsign.ne
          have hmid_ne : deriv f cMid - m ≠ 0 := sub_ne_zero.mpr heq
          have hsign_l : (deriv f cLeft - m) * (deriv f cMid - m) < 0 :=
            lt_of_le_of_ne hle (mul_ne_zero hleft_ne hmid_ne)
          have hfl : ⌊(cMid - cLeft) / ε⌋₊ < n := by
            rw [← hn]
            have hd : cMid - cLeft = (cRight - cLeft) / 2 := by simp only [cMid]; ring
            rw [hd]
            exact natFloor_half_div_lt hε hlen
          exact ih _ hfl ha hmid_l hmid_ab.2.le hsign_l rfl
        · have hpos : 0 < (deriv f cLeft - m) * (deriv f cMid - m) := not_le.mp hle
          rw [mvtSignBisectionLoop_step_right hε hlen hpos]
          have hleft_ne : deriv f cLeft - m ≠ 0 := left_ne_zero_of_mul hsign.ne
          have hsq_pos : 0 < (deriv f cLeft - m) ^ 2 := sq_pos_of_ne_zero hleft_ne
          have hprod :
              (deriv f cLeft - m) ^ 2 * ((deriv f cMid - m) * (deriv f cRight - m)) < 0 := by
            have hassoc :
                (deriv f cLeft - m) ^ 2 * ((deriv f cMid - m) * (deriv f cRight - m)) =
                  ((deriv f cLeft - m) * (deriv f cMid - m)) *
                    ((deriv f cLeft - m) * (deriv f cRight - m)) := by ring
            rw [hassoc]
            exact mul_neg_of_pos_of_neg hpos hsign
          have hsign_r : (deriv f cMid - m) * (deriv f cRight - m) < 0 :=
            neg_of_mul_neg_right hprod hsq_pos.le
          have hfl : ⌊(cRight - cMid) / ε⌋₊ < n := by
            rw [← hn]
            have hd : cRight - cMid = (cRight - cLeft) / 2 := by simp only [cMid]; ring
            rw [hd]
            exact natFloor_half_div_lt hε hlen
          exact ih _ hfl hmid_ab.1.le hmid_r hb hsign_r rfl
    · have hle : cRight - cLeft ≤ ε := not_lt.mp hlen
      rw [mvtSignBisectionLoop_of_le hle]
      have hsub : Icc cLeft cRight ⊆ Icc a b := Icc_subset_Icc ha hb
      obtain ⟨c, hc_mem, hc_deriv⟩ :=
        exists_deriv_eq_of_sign hlr.le (hdfc.mono hsub) hsign
      have hc_ab : c ∈ Ioo a b := ⟨ha.trans_lt hc_mem.1, hc_mem.2.trans_le hb⟩
      exact ⟨c, hc_ab, hc_deriv, midpoint_abs_sub_le hc_mem.1 hc_mem.2 hle⟩

/-- When `f` is differentiable on `(a, b)`, `deriv f` is continuous on `[a, b]`, and
`deriv f a - secantSlope f a b` and `deriv f b - secantSlope f a b` have strict opposite signs,
`mvtSignBisection f a b ε` lies in `(a, b)` and approximates a Mean Value Theorem witness
`c ∈ (a, b)` within `ε / 2`. -/
theorem mvtSignBisection_approx_of_continuousOn_deriv {f : ℝ → ℝ} {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hdfc : ContinuousOn (deriv f) (Icc a b))
    (hsign : (deriv f a - secantSlope f a b) * (deriv f b - secantSlope f a b) < 0) :
    mvtSignBisection f a b ε ∈ Ioo a b ∧
      ∃ c ∈ Ioo a b, HasDerivAt f (secantSlope f a b) c ∧
        |mvtSignBisection f a b ε - c| ≤ ε / 2 := by
  refine ⟨mvtSignBisection_mem_Ioo hab, ?_⟩
  obtain ⟨c, hc_mem, hc_deriv, herr⟩ :=
    mvtSignBisectionLoop_approx_of_continuousOn_deriv hε hdfc le_rfl hab le_rfl hsign
  have hdiff_c : DifferentiableAt ℝ f c :=
    (hfd c hc_mem).differentiableAt (isOpen_Ioo.mem_nhds hc_mem)
  have hhas : HasDerivAt f (secantSlope f a b) c := by
    rw [← hc_deriv]
    exact hdiff_c.hasDerivAt
  exact ⟨c, hc_mem, hhas, herr⟩

end Papers.arxiv_2501_02449
