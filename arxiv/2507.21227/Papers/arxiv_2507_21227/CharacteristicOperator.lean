module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.CharSpace

/-!
# Boundary Trace Integrals and the Characteristic Operator

Characteristic domain geometry, boundary trace integrals `u_lef`, `u_rig`, `v_lef`, `w_rig`, and
the characteristic integral operator `\eqref{IBVP4}` on `LocalCharSpace τ₀ τ₁`, formalized from
Appendix B of `Expanding_rod.tex`.

## Main declarations

- `mem_compactStrip_*`, `mem_rodInterval_*`: characteristic path membership in `[τ₀, τ₁] × [0, 1]`
  and initial data interval `[0, 1]`.
- `uLeft`, `uRight`, `vLeft`, `wRight`: boundary reflection trace functionals in `\eqref{IBVP4}`.
- `charOpU`, `charOpV`, `charOpW`, `charOpRaw`, `charOp`: continuous characteristic integral
  operator on `LocalCharSpace τ₀ τ₁` and its componentwise evaluation lemmas.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`): `\eqref{IBVP4}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Characteristic Path Membership Lemmas -/

/-- Left boundary point `(s, 0)` belongs to `compactStrip τ₀ τ₁` for `s ∈ [τ₀, τ₁]`. -/
theorem mem_compactStrip_const_zero {τ₀ τ₁ s : ℝ} (hs : s ∈ Set.Icc τ₀ τ₁) :
    (s, (0 : ℝ)) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr ⟨hs, zero_mem_rodInterval⟩

/-- Right boundary point `(s, 1)` belongs to `compactStrip τ₀ τ₁` for `s ∈ [τ₀, τ₁]`. -/
theorem mem_compactStrip_const_one {τ₀ τ₁ s : ℝ} (hs : s ∈ Set.Icc τ₀ τ₁) :
    (s, (1 : ℝ)) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr ⟨hs, one_mem_rodInterval⟩

/-- Rightward characteristic endpoint `y + τ - τ₀` lies in `[0, 1]` when `τ + y ≤ 1 + τ₀`. -/
theorem mem_rodInterval_plus_init {τ₀ τ₁ τ y : ℝ}
    (hp : (τ, y) ∈ compactStrip τ₀ τ₁) (hle : τ + y ≤ 1 + τ₀) : y + τ - τ₀ ∈ rodInterval := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp; rw [mem_rodInterval_iff]
  exact ⟨by linarith, by linarith⟩

/-- Rightward characteristic segment from `τ₀` to `τ` stays inside `compactStrip τ₀ τ₁`. -/
theorem mem_compactStrip_plus_init {τ₀ τ₁ τ y s : ℝ} (hp : (τ, y) ∈ compactStrip τ₀ τ₁)
    (hle : τ + y ≤ 1 + τ₀) (hs : s ∈ Set.Icc τ₀ τ) :
    (s, y + τ - s) ∈ compactStrip τ₀ τ₁ := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp ⊢
  exact ⟨⟨hs.1, hs.2.trans hp.1.2⟩, ⟨by linarith [hp.2.1, hs.2], by linarith [hs.1, hle]⟩⟩

/-- Rightward characteristic segment from right boundary hits `(τ, y)` inside `compactStrip`. -/
theorem mem_compactStrip_plus_bdry {τ₀ τ₁ τ y s : ℝ} (hp : (τ, y) ∈ compactStrip τ₀ τ₁)
    (_hge : 1 + τ₀ ≤ τ + y) (hs : s ∈ Set.Icc (τ + y - 1) τ) :
    (s, y + τ - s) ∈ compactStrip τ₀ τ₁ := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp ⊢
  exact ⟨⟨by linarith [_hge, hs.1], hs.2.trans hp.1.2⟩,
    ⟨by linarith [hp.2.1, hs.2], by linarith [hs.1]⟩⟩

/-- Reflected initial point `2 - τ - y + τ₀` for `wRight` lies in `[0, 1]` when
`τ₁ - τ₀ < 1/2`. -/
theorem mem_rodInterval_wRight {τ₀ τ₁ τ y : ℝ} (hp : (τ, y) ∈ compactStrip τ₀ τ₁)
    (hge : 1 + τ₀ ≤ τ + y) (hsmall : τ₁ - τ₀ < 1 / 2) : 2 - τ - y + τ₀ ∈ rodInterval := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp; rw [mem_rodInterval_iff]
  exact ⟨by linarith [hp.1.2, hp.2.2, hsmall], by linarith⟩

/-- Reflected leftward characteristic segment for `wRight` stays inside `compactStrip τ₀ τ₁`. -/
theorem mem_compactStrip_wRight {τ₀ τ₁ τ y s : ℝ} (hp : (τ, y) ∈ compactStrip τ₀ τ₁)
    (_hge : 1 + τ₀ ≤ τ + y) (hsmall : τ₁ - τ₀ < 1 / 2) (hs : s ∈ Set.Icc τ₀ (τ + y - 1)) :
    (s, 2 - τ - y + s) ∈ compactStrip τ₀ τ₁ := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp ⊢
  exact ⟨⟨hs.1, by linarith [hs.2, hp.2.2, hp.1.2]⟩,
    ⟨by linarith [hs.1, hp.1.2, hp.2.2, hsmall], by linarith [hs.2]⟩⟩

/-- Leftward characteristic endpoint `y - τ + τ₀` lies in `[0, 1]` when `τ - y ≤ τ₀`. -/
theorem mem_rodInterval_minus_init {τ₀ τ₁ τ y : ℝ}
    (hp : (τ, y) ∈ compactStrip τ₀ τ₁) (hle : τ - y ≤ τ₀) : y - τ + τ₀ ∈ rodInterval := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp; rw [mem_rodInterval_iff]
  exact ⟨by linarith, by linarith [hp.1.1, hp.2.2]⟩

/-- Leftward characteristic segment from `τ₀` to `τ` stays inside `compactStrip τ₀ τ₁`. -/
theorem mem_compactStrip_minus_init {τ₀ τ₁ τ y s : ℝ} (hp : (τ, y) ∈ compactStrip τ₀ τ₁)
    (hle : τ - y ≤ τ₀) (hs : s ∈ Set.Icc τ₀ τ) :
    (s, y - τ + s) ∈ compactStrip τ₀ τ₁ := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp ⊢
  exact ⟨⟨hs.1, hs.2.trans hp.1.2⟩, ⟨by linarith [hs.1, hle], by linarith [hs.2, hp.2.2]⟩⟩

/-- Leftward characteristic segment from left boundary hits `(τ, y)` inside `compactStrip`. -/
theorem mem_compactStrip_minus_bdry {τ₀ τ₁ τ y s : ℝ} (hp : (τ, y) ∈ compactStrip τ₀ τ₁)
    (hge : τ₀ ≤ τ - y) (hs : s ∈ Set.Icc (τ - y) τ) : (s, y - τ + s) ∈ compactStrip τ₀ τ₁ := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp ⊢
  exact ⟨⟨hge.trans hs.1, hs.2.trans hp.1.2⟩, ⟨by linarith [hs.1], by linarith [hs.2, hp.2.2]⟩⟩

/-- Reflected initial point `τ - y - τ₀` for `vLeft` lies in `[0, 1]` when `τ₁ - τ₀ < 1/2`. -/
theorem mem_rodInterval_vLeft {τ₀ τ₁ τ y : ℝ} (hp : (τ, y) ∈ compactStrip τ₀ τ₁)
    (hge : τ₀ ≤ τ - y) (hsmall : τ₁ - τ₀ < 1 / 2) : τ - y - τ₀ ∈ rodInterval := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp; rw [mem_rodInterval_iff]
  exact ⟨by linarith, by linarith [hp.1.2, hp.2.1, hsmall]⟩

/-- Reflected rightward characteristic segment for `vLeft` stays inside `compactStrip τ₀ τ₁`. -/
theorem mem_compactStrip_vLeft {τ₀ τ₁ τ y s : ℝ} (hp : (τ, y) ∈ compactStrip τ₀ τ₁)
    (_hge : τ₀ ≤ τ - y) (hsmall : τ₁ - τ₀ < 1 / 2) (hs : s ∈ Set.Icc τ₀ (τ - y)) :
    (s, τ - y - s) ∈ compactStrip τ₀ τ₁ := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp ⊢
  exact ⟨⟨hs.1, by linarith [hs.2, hp.2.1, hp.1.2]⟩,
    ⟨by linarith [hs.2], by linarith [hs.1, hp.1.2, hp.2.1, hsmall]⟩⟩

/-! ### 2. Boundary Trace Integrals and Characteristic Operator `\eqref{IBVP4}` -/

/-- Left boundary trace `u_lef(τ, λ)` from `\eqref{IBVP4}`. -/
def uLeft (u₀ : ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (v w : C(compactStrip τ₀ τ₁, ℝ)) (p : compactStrip τ₀ τ₁) : ℝ :=
  u₀ 0 + (1 / 2) * ∫ s in τ₀..max τ₀ (p.1.1 - p.1.2),
    (stripExt hτ v (s, 0) + stripExt hτ w (s, 0))

theorem uLeft_def (u₀ : ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (v w : C(compactStrip τ₀ τ₁, ℝ))
    (p : compactStrip τ₀ τ₁) : uLeft u₀ hτ v w p =
      u₀ 0 + (1 / 2) * ∫ s in τ₀..max τ₀ (p.1.1 - p.1.2),
        (stripExt hτ v (s, 0) + stripExt hτ w (s, 0)) := by rfl

/-- Simplified formula for `uLeft` in the left boundary-influenced region `τ₀ ≤ τ - λ`. -/
theorem uLeft_eq_of_ge (u₀ : ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (v w : C(compactStrip τ₀ τ₁, ℝ))
    {p : compactStrip τ₀ τ₁} (hge : τ₀ ≤ p.1.1 - p.1.2) :
    uLeft u₀ hτ v w p = u₀ 0 + (1 / 2) * ∫ s in τ₀..(p.1.1 - p.1.2),
      (stripExt hτ v (s, 0) + stripExt hτ w (s, 0)) := by rw [uLeft_def, max_eq_right hge]

/-- Right boundary trace `u_rig(τ, λ)` from `\eqref{IBVP4}`. -/
def uRight (u₀ : ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (v w : C(compactStrip τ₀ τ₁, ℝ)) (p : compactStrip τ₀ τ₁) : ℝ :=
  u₀ 1 + (1 / 2) * ∫ s in τ₀..max τ₀ (p.1.1 + p.1.2 - 1),
    (stripExt hτ v (s, 1) + stripExt hτ w (s, 1))

theorem uRight_def (u₀ : ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (v w : C(compactStrip τ₀ τ₁, ℝ))
    (p : compactStrip τ₀ τ₁) : uRight u₀ hτ v w p =
      u₀ 1 + (1 / 2) * ∫ s in τ₀..max τ₀ (p.1.1 + p.1.2 - 1),
        (stripExt hτ v (s, 1) + stripExt hτ w (s, 1)) := by rfl

/-- Simplified formula for `uRight` in the right boundary-influenced region `1 + τ₀ ≤ τ + λ`. -/
theorem uRight_eq_of_ge (u₀ : ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (v w : C(compactStrip τ₀ τ₁, ℝ))
    {p : compactStrip τ₀ τ₁} (hge : 1 + τ₀ ≤ p.1.1 + p.1.2) :
    uRight u₀ hτ v w p = u₀ 1 + (1 / 2) * ∫ s in τ₀..(p.1.1 + p.1.2 - 1),
      (stripExt hτ v (s, 1) + stripExt hτ w (s, 1)) := by
  rw [uRight_def, max_eq_right (by linarith)]

/-- Left boundary null trace `v_lef(τ, λ)` from `\eqref{IBVP4}`. -/
def vLeft (v₀ : ℝ → ℝ) (K : ℝ × ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (u : C(compactStrip τ₀ τ₁, ℝ)) (p : compactStrip τ₀ τ₁) : ℝ :=
  v₀ (clampIcc 0 1 (p.1.1 - p.1.2 - τ₀)) -
    ∫ s in τ₀..max τ₀ (p.1.1 - p.1.2), kernExt K hτ u (s, p.1.1 - p.1.2 - s)

theorem vLeft_def (v₀ : ℝ → ℝ) (K : ℝ × ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (u : C(compactStrip τ₀ τ₁, ℝ)) (p : compactStrip τ₀ τ₁) :
    vLeft v₀ K hτ u p = v₀ (clampIcc 0 1 (p.1.1 - p.1.2 - τ₀)) -
      ∫ s in τ₀..max τ₀ (p.1.1 - p.1.2),
        K (stripClamp τ₀ τ₁ hτ (s, p.1.1 - p.1.2 - s)).1 *
          Real.exp (-2 * stripExt hτ u (s, p.1.1 - p.1.2 - s)) := by
  simp only [vLeft, kernExt_def]

/-- Simplified formula for `vLeft` in the left boundary-influenced region `τ₀ ≤ τ - λ`. -/
theorem vLeft_eq_of_ge (v₀ : ℝ → ℝ) (K : ℝ × ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (hsmall : τ₁ - τ₀ < 1 / 2) (u : C(compactStrip τ₀ τ₁, ℝ)) {p : compactStrip τ₀ τ₁}
    (hge : τ₀ ≤ p.1.1 - p.1.2) : vLeft v₀ K hτ u p = v₀ (p.1.1 - p.1.2 - τ₀) -
      ∫ s in τ₀..(p.1.1 - p.1.2), K (stripClamp τ₀ τ₁ hτ (s, p.1.1 - p.1.2 - s)).1 *
        Real.exp (-2 * stripExt hτ u (s, p.1.1 - p.1.2 - s)) := by
  rw [vLeft_def, clampIcc_eq_self_rod (mem_rodInterval_vLeft p.2 hge hsmall), max_eq_right hge]

/-- Right boundary null trace `w_rig(τ, λ)` from `\eqref{IBVP4}`. -/
def wRight (w₀ : ℝ → ℝ) (K : ℝ × ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (u : C(compactStrip τ₀ τ₁, ℝ)) (p : compactStrip τ₀ τ₁) : ℝ :=
  w₀ (clampIcc 0 1 (2 - p.1.1 - p.1.2 + τ₀)) -
    ∫ s in τ₀..max τ₀ (p.1.1 + p.1.2 - 1), kernExt K hτ u (s, 2 - p.1.1 - p.1.2 + s)

theorem wRight_def (w₀ : ℝ → ℝ) (K : ℝ × ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (u : C(compactStrip τ₀ τ₁, ℝ)) (p : compactStrip τ₀ τ₁) :
    wRight w₀ K hτ u p = w₀ (clampIcc 0 1 (2 - p.1.1 - p.1.2 + τ₀)) -
      ∫ s in τ₀..max τ₀ (p.1.1 + p.1.2 - 1),
        K (stripClamp τ₀ τ₁ hτ (s, 2 - p.1.1 - p.1.2 + s)).1 *
          Real.exp (-2 * stripExt hτ u (s, 2 - p.1.1 - p.1.2 + s)) := by
  simp only [wRight, kernExt_def]

/-- Simplified formula for `wRight` in the right boundary-influenced region `1 + τ₀ ≤ τ + λ`. -/
theorem wRight_eq_of_ge (w₀ : ℝ → ℝ) (K : ℝ × ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (hsmall : τ₁ - τ₀ < 1 / 2) (u : C(compactStrip τ₀ τ₁, ℝ)) {p : compactStrip τ₀ τ₁}
    (hge : 1 + τ₀ ≤ p.1.1 + p.1.2) : wRight w₀ K hτ u p = w₀ (2 - p.1.1 - p.1.2 + τ₀) -
      ∫ s in τ₀..(p.1.1 + p.1.2 - 1), K (stripClamp τ₀ τ₁ hτ (s, 2 - p.1.1 - p.1.2 + s)).1 *
        Real.exp (-2 * stripExt hτ u (s, 2 - p.1.1 - p.1.2 + s)) := by
  rw [wRight_def, clampIcc_eq_self_rod (mem_rodInterval_wRight p.2 hge hsmall),
    max_eq_right (by linarith)]

private theorem continuous_rodClampComp {τ₀ τ₁ : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h rodInterval)
    {φ : compactStrip τ₀ τ₁ → ℝ} (hφ : Continuous φ) :
    Continuous fun p : compactStrip τ₀ τ₁ ↦ h (clampIcc 0 1 (φ p)) :=
  hh.domRestrict.comp
    (((continuous_clampIcc 0 1).comp hφ).subtype_mk fun p ↦ clampIcc_mem_rodInterval (φ p))

private theorem continuous_bdryTerm (bc : BdryCondition) {X : Type*} [TopologicalSpace X]
    {u w : X → ℝ} (hu : Continuous u) (hw : Continuous w) :
    Continuous fun x ↦ bdryTerm bc (u x) (w x) := by
  cases bc with
  | dirichlet => simp only [bdryTerm_dirichlet]; exact hw.neg
  | robin σ =>
      simp only [bdryTerm_robin]
      exact hw.sub (continuous_const.mul (Real.continuous_sinh.comp hu))

private theorem continuous_uTrace {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (c₀ y₀ : ℝ)
    (v w : C(compactStrip τ₀ τ₁, ℝ)) {b : compactStrip τ₀ τ₁ → ℝ} (hb : Continuous b) :
    Continuous fun p : compactStrip τ₀ τ₁ ↦
      c₀ + (1 / 2) * ∫ s in τ₀..b p, (stripExt hτ v (s, y₀) + stripExt hτ w (s, y₀)) :=
  continuous_const.add (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((continuous_stripExt hτ v).comp (continuous_snd.prodMk continuous_const)).add
        ((continuous_stripExt hτ w).comp (continuous_snd.prodMk continuous_const))) hb))

private theorem continuous_charTrace {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (u : C(compactStrip τ₀ τ₁, ℝ))
    {g₀ b : compactStrip τ₀ τ₁ → ℝ} (hg₀ : Continuous g₀) (hb : Continuous b)
    {γ : compactStrip τ₀ τ₁ → ℝ → ℝ × ℝ} (hγ : Continuous γ.uncurry) :
    Continuous fun p : compactStrip τ₀ τ₁ ↦ g₀ p - ∫ s in τ₀..b p, kernExt K hτ u (γ p s) :=
  hg₀.sub (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p s ↦ kernExt K hτ u (γ p s)) ((continuous_kernExt hτ hK u).comp hγ) hb)

/-- First component `ū` of `\eqref{IBVP4}`. -/
def charOpU {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ rodInterval) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (v w : C(compactStrip τ₀ τ₁, ℝ)) : C(compactStrip τ₀ τ₁, ℝ) where
  toFun p := u₀ (clampIcc 0 1 p.1.2) +
    (1 / 2) * ∫ s in τ₀..p.1.1, (stripExt hτ v (s, p.1.2) + stripExt hτ w (s, p.1.2))
  continuous_toFun := by
    have harg : Continuous fun q : compactStrip τ₀ τ₁ × ℝ ↦ (q.2, q.1.1.2) :=
      continuous_snd.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    exact (continuous_rodClampComp hu₀ (continuous_snd.comp continuous_subtype_val)).add
      (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (((continuous_stripExt hτ v).comp harg).add ((continuous_stripExt hτ w).comp harg))
        (continuous_fst.comp continuous_subtype_val)))

private theorem continuous_charOpBranch (bc : BdryCondition) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (u v w : C(compactStrip τ₀ τ₁, ℝ)) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ rodInterval) (hh₂ : ContinuousOn h₂ rodInterval) (u₀_end y₀ : ℝ)
    {φ₁ φ₂ b ψ : compactStrip τ₀ τ₁ → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb : Continuous b) (hψ : Continuous ψ)
    {γ₁ γ₂ : compactStrip τ₀ τ₁ → ℝ → ℝ × ℝ} (hγ₁ : Continuous γ₁.uncurry)
    (hγ₂ : Continuous γ₂.uncurry) {th : ℝ}
    (hglue : ∀ p : compactStrip τ₀ τ₁, ψ p = th →
      h₁ (clampIcc 0 1 (φ₁ p)) = bdryTerm bc
        (u₀_end + (1 / 2) * ∫ s in τ₀..b p, (stripExt hτ v (s, y₀) + stripExt hτ w (s, y₀)))
        (h₂ (clampIcc 0 1 (φ₂ p)) - ∫ s in τ₀..b p, kernExt K hτ u (γ₁ p s))) :
    Continuous fun p : compactStrip τ₀ τ₁ ↦
      (if ψ p ≤ th then h₁ (clampIcc 0 1 (φ₁ p)) else bdryTerm bc
        (u₀_end + (1 / 2) * ∫ s in τ₀..b p, (stripExt hτ v (s, y₀) + stripExt hτ w (s, y₀)))
        (h₂ (clampIcc 0 1 (φ₂ p)) - ∫ s in τ₀..b p, kernExt K hτ u (γ₁ p s))) -
        ∫ s in b p..p.1.1, kernExt K hτ u (γ₂ p s) := by
  have htrace := continuous_charTrace hτ hK u (continuous_rodClampComp hh₂ hφ₂) hb hγ₁
  have hleft := (continuous_rodClampComp hh₁ hφ₁).if_le
    (continuous_bdryTerm bc (continuous_uTrace hτ u₀_end y₀ v w hb) htrace)
    hψ continuous_const hglue
  exact hleft.sub (continuous_parametric_intervalIntegral_two
    (F := fun p s ↦ kernExt K hτ u (γ₂ p s)) ((continuous_kernExt hτ hK u).comp hγ₂)
    hb (continuous_fst.comp continuous_subtype_val))

/-- Second component `v̄` of `\eqref{IBVP4}`. -/
def charOpV (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (u v w : C(compactStrip τ₀ τ₁, ℝ)) : C(compactStrip τ₀ τ₁, ℝ) where
  toFun p :=
    (if p.1.1 + p.1.2 ≤ 1 + τ₀ then v₀ (clampIcc 0 1 (p.1.2 + p.1.1 - τ₀))
      else bdryTerm bc (uRight u₀ hτ v w p) (wRight w₀ K hτ u p)) -
      ∫ s in max τ₀ (p.1.1 + p.1.2 - 1)..p.1.1, kernExt K hτ u (s, p.1.2 + p.1.1 - s)
  continuous_toFun := by
    have hτp : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hlam : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hφ₁ : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.2 + p.1.1 - τ₀ :=
      (hlam.add hτp).sub continuous_const
    have hφ₂ : Continuous fun p : compactStrip τ₀ τ₁ ↦ 2 - p.1.1 - p.1.2 + τ₀ :=
      ((continuous_const.sub hτp).sub hlam).add continuous_const
    have hb : Continuous fun p : compactStrip τ₀ τ₁ ↦ max τ₀ (p.1.1 + p.1.2 - 1) :=
      continuous_const.max ((hτp.add hlam).sub continuous_const)
    have hψ : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.1 + p.1.2 := hτp.add hlam
    have hγ₁ : Continuous (Function.uncurry fun (p : compactStrip τ₀ τ₁) (s : ℝ) ↦
        (s, 2 - p.1.1 - p.1.2 + s)) :=
      continuous_snd.prodMk
        (((continuous_const.sub (hτp.comp continuous_fst)).sub
          (hlam.comp continuous_fst)).add continuous_snd)
    have hγ₂ : Continuous (Function.uncurry fun (p : compactStrip τ₀ τ₁) (s : ℝ) ↦
        (s, p.1.2 + p.1.1 - s)) :=
      continuous_snd.prodMk (((hlam.add hτp).comp continuous_fst).sub continuous_snd)
    exact continuous_charOpBranch bc hτ hK u v w hinit.cont_v hinit.cont_w (u₀ 1) 1
      hφ₁ hφ₂ hb hψ hγ₁ hγ₂ (th := 1 + τ₀) fun p hp ↦ by
        simp only [show p.1.2 + p.1.1 - τ₀ = 1 by linarith,
          show 2 - p.1.1 - p.1.2 + τ₀ = 1 by linarith,
          max_eq_left (by linarith : p.1.1 + p.1.2 - 1 ≤ τ₀),
          clampIcc_eq_self_rod one_mem_rodInterval, intervalIntegral.integral_same,
          mul_zero, add_zero, sub_zero]
        exact hinit.bdry_one.symm

/-- Third component `w̄` of `\eqref{IBVP4}`. -/
def charOpW (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (u v w : C(compactStrip τ₀ τ₁, ℝ)) : C(compactStrip τ₀ τ₁, ℝ) where
  toFun p :=
    (if p.1.1 - p.1.2 ≤ τ₀ then w₀ (clampIcc 0 1 (p.1.2 - p.1.1 + τ₀))
      else bdryTerm bc (uLeft u₀ hτ v w p) (vLeft v₀ K hτ u p)) -
      ∫ s in max τ₀ (p.1.1 - p.1.2)..p.1.1, kernExt K hτ u (s, p.1.2 - p.1.1 + s)
  continuous_toFun := by
    have hτp : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hlam : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hφ₁ : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.2 - p.1.1 + τ₀ :=
      (hlam.sub hτp).add continuous_const
    have hφ₂ : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.1 - p.1.2 - τ₀ :=
      (hτp.sub hlam).sub continuous_const
    have hb : Continuous fun p : compactStrip τ₀ τ₁ ↦ max τ₀ (p.1.1 - p.1.2) :=
      continuous_const.max (hτp.sub hlam)
    have hψ : Continuous fun p : compactStrip τ₀ τ₁ ↦ p.1.1 - p.1.2 := hτp.sub hlam
    have hγ₁ : Continuous (Function.uncurry fun (p : compactStrip τ₀ τ₁) (s : ℝ) ↦
        (s, p.1.1 - p.1.2 - s)) :=
      continuous_snd.prodMk (((hτp.sub hlam).comp continuous_fst).sub continuous_snd)
    have hγ₂ : Continuous (Function.uncurry fun (p : compactStrip τ₀ τ₁) (s : ℝ) ↦
        (s, p.1.2 - p.1.1 + s)) :=
      continuous_snd.prodMk (((hlam.sub hτp).comp continuous_fst).add continuous_snd)
    exact continuous_charOpBranch bc hτ hK u v w hinit.cont_w hinit.cont_v (u₀ 0) 0
      hφ₁ hφ₂ hb hψ hγ₁ hγ₂ (th := τ₀) fun p hp ↦ by
        simp only [show p.1.2 - p.1.1 + τ₀ = 0 by linarith,
          show p.1.1 - p.1.2 - τ₀ = 0 by linarith,
          max_eq_left (by linarith : p.1.1 - p.1.2 ≤ τ₀),
          clampIcc_eq_self_rod zero_mem_rodInterval, intervalIntegral.integral_same,
          mul_zero, add_zero, sub_zero]
        exact hinit.bdry_zero.symm

/-- Characteristic integral operator `\eqref{IBVP4}` from a compatible initial triple. -/
def charOpRaw (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (_hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (z : LocalCharSpace τ₀ τ₁) :
    LocalCharSpace τ₀ τ₁ :=
  mkCharTuple (charOpU hinit.cont_u hτ (z 1) (z 2))
    (charOpV bc hinit hτ hK (z 0) (z 1) (z 2)) (charOpW bc hinit hτ hK (z 0) (z 1) (z 2))

/-- Characteristic integral operator `ℱ` from `\eqref{IBVP4}` for `C^2 × C^1` Cauchy data
`(f, g)`. -/
def charOp (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g) :
    LocalCharSpace τ₀ τ₁ → LocalCharSpace τ₀ τ₁ :=
  charOpRaw bc hinit.compatibleInitTriple hτ hsmall hK

theorem charOp_def (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g) :
    charOp bc f g hτ hsmall hK hinit =
      charOpRaw bc hinit.compatibleInitTriple hτ hsmall hK := by rfl

@[simp] theorem charOpRaw_apply_u (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (z : LocalCharSpace τ₀ τ₁) (p : compactStrip τ₀ τ₁) :
    charOpRaw bc hinit hτ hsmall hK z 0 p = u₀ p.1.2 + (1 / 2) * ∫ s in τ₀..p.1.1,
      (stripExt hτ (z 1) (s, p.1.2) + stripExt hτ (z 2) (s, p.1.2)) := by
  dsimp only [charOpRaw]
  simp only [mkCharTuple_zero, charOpU, ContinuousMap.coe_mk,
    clampIcc_eq_self_rod (mem_compactStrip_iff.mp p.2).2]

/-- Evaluation of the second component of `charOpRaw` in the initial-data region
`τ + λ ≤ 1 + τ₀`. -/
theorem charOpRaw_apply_v_le (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (z : LocalCharSpace τ₀ τ₁) {p : compactStrip τ₀ τ₁} (hle : p.1.1 + p.1.2 ≤ 1 + τ₀) :
    charOpRaw bc hinit hτ hsmall hK z 1 p = v₀ (p.1.2 + p.1.1 - τ₀) -
      ∫ s in τ₀..p.1.1, K (stripClamp τ₀ τ₁ hτ (s, p.1.2 + p.1.1 - s)).1 *
        Real.exp (-2 * stripExt hτ (z 0) (s, p.1.2 + p.1.1 - s)) := by
  dsimp only [charOpRaw]
  simp only [mkCharTuple_one, charOpV, ContinuousMap.coe_mk, kernExt_def,
    ite_eq_left_iff.mpr (fun h ↦ (h hle).elim),
    clampIcc_eq_self_rod (mem_rodInterval_plus_init p.2 hle),
    max_eq_left (by linarith : p.1.1 + p.1.2 - 1 ≤ τ₀)]

/-- Evaluation of the second component of `charOpRaw` in the right boundary region
`1 + τ₀ ≤ τ + λ`. -/
theorem charOpRaw_apply_v_ge (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (z : LocalCharSpace τ₀ τ₁) {p : compactStrip τ₀ τ₁} (hge : 1 + τ₀ ≤ p.1.1 + p.1.2) :
    charOpRaw bc hinit hτ hsmall hK z 1 p =
      bdryTerm bc (uRight u₀ hτ (z 1) (z 2) p) (wRight w₀ K hτ (z 0) p) -
        ∫ s in (p.1.1 + p.1.2 - 1)..p.1.1,
          K (stripClamp τ₀ τ₁ hτ (s, p.1.2 + p.1.1 - s)).1 *
            Real.exp (-2 * stripExt hτ (z 0) (s, p.1.2 + p.1.1 - s)) := by
  by_cases hle : p.1.1 + p.1.2 ≤ 1 + τ₀
  · rw [charOpRaw_apply_v_le bc hinit hτ hsmall hK z hle]
    simp only [uRight_def, wRight_def, show p.1.2 + p.1.1 - τ₀ = 1 by linarith,
      show 2 - p.1.1 - p.1.2 + τ₀ = 1 by linarith, show p.1.1 + p.1.2 - 1 = τ₀ by linarith,
      max_self, clampIcc_eq_self_rod one_mem_rodInterval, intervalIntegral.integral_same,
      mul_zero, add_zero, sub_zero, hinit.bdry_one]
  · dsimp only [charOpRaw]
    simp only [mkCharTuple_one, charOpV, ContinuousMap.coe_mk, kernExt_def,
      ite_eq_right_iff.mpr (fun h ↦ (hle h).elim),
      max_eq_right (by linarith : τ₀ ≤ p.1.1 + p.1.2 - 1)]

/-- Evaluation of the third component of `charOpRaw` in the initial-data region `τ - λ ≤ τ₀`. -/
theorem charOpRaw_apply_w_le (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (z : LocalCharSpace τ₀ τ₁) {p : compactStrip τ₀ τ₁} (hle : p.1.1 - p.1.2 ≤ τ₀) :
    charOpRaw bc hinit hτ hsmall hK z 2 p = w₀ (p.1.2 - p.1.1 + τ₀) -
      ∫ s in τ₀..p.1.1, K (stripClamp τ₀ τ₁ hτ (s, p.1.2 - p.1.1 + s)).1 *
        Real.exp (-2 * stripExt hτ (z 0) (s, p.1.2 - p.1.1 + s)) := by
  dsimp only [charOpRaw]
  simp only [mkCharTuple_two, charOpW, ContinuousMap.coe_mk, kernExt_def,
    ite_eq_left_iff.mpr (fun h ↦ (h hle).elim),
    clampIcc_eq_self_rod (mem_rodInterval_minus_init p.2 hle), max_eq_left hle]

/-- Evaluation of the third component of `charOpRaw` in the left boundary region `τ₀ ≤ τ - λ`. -/
theorem charOpRaw_apply_w_ge (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (z : LocalCharSpace τ₀ τ₁) {p : compactStrip τ₀ τ₁} (hge : τ₀ ≤ p.1.1 - p.1.2) :
    charOpRaw bc hinit hτ hsmall hK z 2 p =
      bdryTerm bc (uLeft u₀ hτ (z 1) (z 2) p) (vLeft v₀ K hτ (z 0) p) -
        ∫ s in (p.1.1 - p.1.2)..p.1.1,
          K (stripClamp τ₀ τ₁ hτ (s, p.1.2 - p.1.1 + s)).1 *
            Real.exp (-2 * stripExt hτ (z 0) (s, p.1.2 - p.1.1 + s)) := by
  by_cases hle : p.1.1 - p.1.2 ≤ τ₀
  · rw [charOpRaw_apply_w_le bc hinit hτ hsmall hK z hle]
    simp only [uLeft_def, vLeft_def, show p.1.2 - p.1.1 + τ₀ = 0 by linarith,
      show p.1.1 - p.1.2 = τ₀ by linarith, sub_self, max_self,
      clampIcc_eq_self_rod zero_mem_rodInterval, intervalIntegral.integral_same,
      mul_zero, add_zero, sub_zero, hinit.bdry_zero]
  · dsimp only [charOpRaw]
    simp only [mkCharTuple_two, charOpW, ContinuousMap.coe_mk, kernExt_def,
      ite_eq_right_iff.mpr (fun h ↦ (hle h).elim),
      max_eq_right hge]

@[simp] theorem charOp_apply_u (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (z : LocalCharSpace τ₀ τ₁) (p : compactStrip τ₀ τ₁) :
    charOp bc f g hτ hsmall hK hinit z 0 p = f p.1.2 + (1 / 2) * ∫ s in τ₀..p.1.1,
      (stripExt hτ (z 1) (s, p.1.2) + stripExt hτ (z 2) (s, p.1.2)) :=
  charOpRaw_apply_u bc hinit.compatibleInitTriple hτ hsmall hK z p

/-- Evaluation of the second component of `charOp` in the initial-data region `τ + λ ≤ 1 + τ₀`. -/
theorem charOp_apply_v_le (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (z : LocalCharSpace τ₀ τ₁)
    {p : compactStrip τ₀ τ₁} (hle : p.1.1 + p.1.2 ≤ 1 + τ₀) :
    charOp bc f g hτ hsmall hK hinit z 1 p =
      g (p.1.2 + p.1.1 - τ₀) + derivWithin f rodInterval (p.1.2 + p.1.1 - τ₀) -
        ∫ s in τ₀..p.1.1, K (stripClamp τ₀ τ₁ hτ (s, p.1.2 + p.1.1 - s)).1 *
          Real.exp (-2 * stripExt hτ (z 0) (s, p.1.2 + p.1.1 - s)) :=
  charOpRaw_apply_v_le bc hinit.compatibleInitTriple hτ hsmall hK z hle

/-- Evaluation of the second component of `charOp` in the right boundary region `1 + τ₀ ≤ τ + λ`.
-/
theorem charOp_apply_v_ge (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (z : LocalCharSpace τ₀ τ₁)
    {p : compactStrip τ₀ τ₁} (hge : 1 + τ₀ ≤ p.1.1 + p.1.2) :
    charOp bc f g hτ hsmall hK hinit z 1 p =
      bdryTerm bc (uRight f hτ (z 1) (z 2) p)
          (wRight (fun y ↦ g y - derivWithin f rodInterval y) K hτ (z 0) p) -
        ∫ s in (p.1.1 + p.1.2 - 1)..p.1.1, K (stripClamp τ₀ τ₁ hτ (s, p.1.2 + p.1.1 - s)).1 *
          Real.exp (-2 * stripExt hτ (z 0) (s, p.1.2 + p.1.1 - s)) :=
  charOpRaw_apply_v_ge bc hinit.compatibleInitTriple hτ hsmall hK z hge

/-- Evaluation of the third component of `charOp` in the initial-data region `τ - λ ≤ τ₀`. -/
theorem charOp_apply_w_le (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (z : LocalCharSpace τ₀ τ₁)
    {p : compactStrip τ₀ τ₁} (hle : p.1.1 - p.1.2 ≤ τ₀) :
    charOp bc f g hτ hsmall hK hinit z 2 p =
      g (p.1.2 - p.1.1 + τ₀) - derivWithin f rodInterval (p.1.2 - p.1.1 + τ₀) -
        ∫ s in τ₀..p.1.1, K (stripClamp τ₀ τ₁ hτ (s, p.1.2 - p.1.1 + s)).1 *
          Real.exp (-2 * stripExt hτ (z 0) (s, p.1.2 - p.1.1 + s)) :=
  charOpRaw_apply_w_le bc hinit.compatibleInitTriple hτ hsmall hK z hle

/-- Evaluation of the third component of `charOp` in the left boundary region `τ₀ ≤ τ - λ`. -/
theorem charOp_apply_w_ge (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (z : LocalCharSpace τ₀ τ₁)
    {p : compactStrip τ₀ τ₁} (hge : τ₀ ≤ p.1.1 - p.1.2) :
    charOp bc f g hτ hsmall hK hinit z 2 p =
      bdryTerm bc (uLeft f hτ (z 1) (z 2) p)
          (vLeft (fun y ↦ g y + derivWithin f rodInterval y) K hτ (z 0) p) -
        ∫ s in (p.1.1 - p.1.2)..p.1.1, K (stripClamp τ₀ τ₁ hτ (s, p.1.2 - p.1.1 + s)).1 *
          Real.exp (-2 * stripExt hτ (z 0) (s, p.1.2 - p.1.1 + s)) :=
  charOpRaw_apply_w_ge bc hinit.compatibleInitTriple hτ hsmall hK z hge

end Papers.arxiv_2507_21227
