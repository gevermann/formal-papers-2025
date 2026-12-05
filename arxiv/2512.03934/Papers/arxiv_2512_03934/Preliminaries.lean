/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thi Van Hang, Felipe Lara, Nguyen
   Dong Yen, "Discontinuous Strongly Quasiconvex Functions", arXiv:2512.03934,
   https://arxiv.org/abs/2512.03934. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrongQuasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2: Preliminaries

Formalization of Section 2 of *Discontinuous Strongly Quasiconvex Functions*
(`arXiv:2512.03934`, Hang–Lara–Yen).

## Main declarations

- **Properness, effective domain, and canonical extension**:
  `Papers.arxiv_2512_03934.IsProper`, `Papers.arxiv_2512_03934.effectiveDomain`,
  `Papers.arxiv_2512_03934.canonicalExt`,
  `Papers.arxiv_2512_03934.canonicalExt_proper`,
  `Papers.arxiv_2512_03934.isStronglyQuasiconvexERealOn_canonicalExt_iff`.
- **Semicontinuity on subsets**:
  `Papers.arxiv_2512_03934.lowerSemicontinuousWithinAt_iff_exists_isOpen`,
  `Papers.arxiv_2512_03934.upperSemicontinuousWithinAt_iff_exists_isOpen`.
- **Domain convexity and uniqueness of minimizers**:
  `Papers.arxiv_2512_03934.IsStronglyQuasiconvexERealOn`,
  `Papers.arxiv_2512_03934.convex_effectiveDomain_of_sqc_ineq`,
  `Papers.arxiv_2512_03934.isStronglyQuasiconvexERealOn_univ_of_sqc_ineq`,
  `Papers.arxiv_2512_03934.unique_isMinOn_of_sqc`,
  `Papers.arxiv_2512_03934.unique_isMinOn_of_isStronglyQuasiconvexERealOn`,
  `Papers.arxiv_2512_03934.isStronglyQuasiconvexERealOn_canonicalExt_of_strongConvexOn`.
- **Euclidean squared norm and nonconvex strongly quasiconvex witness**:
  `Papers.arxiv_2512_03934.norm_sq_convex_comb_eq`,
  `Papers.arxiv_2512_03934.ex1_strongConvexOn`,
  `Papers.arxiv_2512_03934.ex1_strongQuasiconvexOn`,
  `Papers.arxiv_2512_03934.ex1aFun`,
  `Papers.arxiv_2512_03934.ex1aFun_continuous`,
  `Papers.arxiv_2512_03934.ex1aFun_norm_mono`,
  `Papers.arxiv_2512_03934.ex1a_strongQuasiconvexOn`,
  `Papers.arxiv_2512_03934.ex1a_not_convexOn`,
  `Papers.arxiv_2512_03934.ex1a_not_strongConvexOn`.

## Source correspondence

Anchored to `SQC_functions_arXiv.tex`, Section 2:

- Properness and effective domain $\mathrm{dom}\,f := \{x \mid f(x) < +\infty\}$:
  `IsProper`, `effectiveDomain`.
- Strong quasiconvexity inequality (1) implying nonempty convex effective domain:
  `convex_effectiveDomain_of_sqc_ineq`, `isStronglyQuasiconvexERealOn_univ_of_sqc_ineq`.
- Canonical `+\infty`-extension $\tilde f$ and neighborhood l.s.c./u.s.c. definitions on $\Omega$:
  `canonicalExt`, `canonicalExt_proper`, `isStronglyQuasiconvexERealOn_canonicalExt_iff`,
  `lowerSemicontinuousWithinAt_iff_exists_isOpen`,
  `upperSemicontinuousWithinAt_iff_exists_isOpen` (with continuity on $\Omega$ handled by
  Mathlib's `continuousWithinAt_iff_lower_upperSemicontinuousWithinAt`).
- Uniqueness of minimizers on convex $C \subset \mathrm{dom}\,f$ without l.s.c.:
  `unique_isMinOn_of_sqc`, `unique_isMinOn_of_isStronglyQuasiconvexERealOn` (and
  `StrongQuasiconvexOn.unique_isMinOn` for real-valued functions).
- Strong convexity (2) implies strong quasiconvexity (1):
  `StrongConvexOn.strongQuasiconvexOn`,
  `isStronglyQuasiconvexERealOn_canonicalExt_of_strongConvexOn`.
- Example 2.1: `norm_sq_convex_comb_eq`, `ex1_strongConvexOn`, `ex1_strongQuasiconvexOn`,
  `ex1_isStronglyQuasiconvexERealOn`.
- Example 2.2: `ex1aFun`, `ex1aFun_eq_rpow`, `ex1aFun_continuous`, `ex1aFun_norm_mono`,
  `ex1a_strongQuasiconvexOn`, `ex1a_not_convexOn`, `ex1a_not_strongConvexOn`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2512_03934

/-! ### Properness, effective domain, and canonical `+\infty` extension -/

section ProperAndExt

variable {E : Type*}

/-- An extended-real function `f : E → EReal` is *proper* if it never takes the value `⊥` (`-∞`)
and takes a finite real value (equivalently, `f x ≠ ⊤`) at least at one point. -/
def IsProper (f : E → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

/-- Definitional unfolding of `IsProper`. -/
theorem isProper_def (f : E → EReal) :
    IsProper f = ((∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤) :=
  rfl

/-- Logical characterization of `IsProper`. -/
@[simp, grind =]
theorem isProper_iff {f : E → EReal} :
    IsProper f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ :=
  Iff.rfl

/-- Properness expressed in terms of strict lower bounds `⊥ < f x` and finite real witnesses
`∃ r : ℝ, f x = (r : EReal)`. -/
theorem isProper_iff_real {f : E → EReal} :
    IsProper f ↔ (∀ x, ⊥ < f x) ∧ ∃ x, ∃ r : ℝ, f x = (r : EReal) := by
  simp only [isProper_iff, bot_lt_iff_ne_bot]
  refine and_congr_right fun hbot ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x, (f x).toReal, ?_⟩, ?_⟩
  · exact (EReal.coe_toReal hx (hbot x)).symm
  · rintro ⟨x, r, hr⟩
    exact ⟨x, hr ▸ EReal.coe_ne_top r⟩

/-- The effective domain `dom f := {x | f x < ⊤}` of an extended-real function `f : E → EReal`. -/
def effectiveDomain (f : E → EReal) : Set E :=
  {x | f x < ⊤}

/-- Definitional unfolding of `effectiveDomain`. -/
theorem effectiveDomain_def (f : E → EReal) :
    effectiveDomain f = {x | f x < ⊤} :=
  rfl

/-- Membership characterization for `effectiveDomain`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {f : E → EReal} {x : E} :
    x ∈ effectiveDomain f ↔ f x < ⊤ :=
  Iff.rfl

/-- The effective domain `{x | f x < ⊤}` coincides with `{x | f x ≠ ⊤}`. -/
theorem effectiveDomain_eq_setOf_ne_top (f : E → EReal) :
    effectiveDomain f = {x | f x ≠ ⊤} := by
  ext x
  exact lt_top_iff_ne_top (a := f x)

/-- A proper extended-real function has a nonempty effective domain. -/
theorem IsProper.effectiveDomain_nonempty {f : E → EReal} (hf : IsProper f) :
    (effectiveDomain f).Nonempty := by
  obtain ⟨x, hx⟩ := hf.2
  exact ⟨x, lt_top_iff_ne_top.mpr hx⟩

/-- The canonical `+\infty` extension of a real-valued function `f : E → ℝ` from a domain
`Ω : Set E` to all of `E`, agreeing with `f` on `Ω` and taking `⊤` (`+∞`) outside `Ω`. -/
noncomputable def canonicalExt (Ω : Set E) (f : E → ℝ) (x : E) : EReal := by
  classical exact if x ∈ Ω then (f x : EReal) else ⊤

/-- Definitional unfolding of `canonicalExt`. -/
theorem canonicalExt_def (Ω : Set E) (f : E → ℝ) (x : E) :
    canonicalExt Ω f x = (by classical exact if x ∈ Ω then (f x : EReal) else ⊤) :=
  rfl

/-- Inside `Ω`, `canonicalExt Ω f` agrees with `(f x : EReal)`. -/
@[simp, grind =]
theorem canonicalExt_of_mem {Ω : Set E} {f : E → ℝ} {x : E} (hx : x ∈ Ω) :
    canonicalExt Ω f x = (f x : EReal) := by
  classical simp [canonicalExt_def, hx]

/-- Outside `Ω`, `canonicalExt Ω f` equals `⊤`. -/
@[simp, grind =]
theorem canonicalExt_of_notMem {Ω : Set E} {f : E → ℝ} {x : E} (hx : x ∉ Ω) :
    canonicalExt Ω f x = ⊤ := by
  classical simp [canonicalExt_def, hx]

/-- The canonical `+\infty` extension never takes the value `⊥`. -/
@[simp]
theorem canonicalExt_ne_bot (Ω : Set E) (f : E → ℝ) (x : E) :
    canonicalExt Ω f x ≠ ⊥ := by
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- The canonical `+\infty` extension is finite (`≠ ⊤`) precisely on `Ω`. -/
theorem canonicalExt_ne_top_iff {Ω : Set E} {f : E → ℝ} {x : E} :
    canonicalExt Ω f x ≠ ⊤ ↔ x ∈ Ω := by
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- The effective domain of `canonicalExt Ω f` equals `Ω`. -/
@[simp]
theorem effectiveDomain_canonicalExt (Ω : Set E) (f : E → ℝ) :
    effectiveDomain (canonicalExt Ω f) = Ω := by
  ext x
  simp [effectiveDomain_eq_setOf_ne_top, canonicalExt_ne_top_iff]

/-- The `{x | ... ≠ ⊤}` domain of `canonicalExt Ω f` equals `Ω`. -/
theorem setOf_canonicalExt_ne_top (Ω : Set E) (f : E → ℝ) :
    {x | canonicalExt Ω f x ≠ ⊤} = Ω := by
  ext x
  exact canonicalExt_ne_top_iff

/-- On `Set.univ`, `canonicalExt` reduces to the coercion `(f x : EReal)`. -/
theorem canonicalExt_univ (f : E → ℝ) (x : E) :
    canonicalExt Set.univ f x = (f x : EReal) :=
  canonicalExt_of_mem (Set.mem_univ x)

/-- If `Ω` is nonempty, the canonical `+\infty` extension `canonicalExt Ω f` is proper. -/
theorem canonicalExt_proper {Ω : Set E} (hΩ : Ω.Nonempty) (f : E → ℝ) :
    IsProper (canonicalExt Ω f) := by
  obtain ⟨x, hx⟩ := hΩ
  exact ⟨canonicalExt_ne_bot Ω f, ⟨x, canonicalExt_ne_top_iff.mpr hx⟩⟩

/-- `canonicalExt Ω f` is proper if and only if `Ω` is nonempty. -/
theorem isProper_canonicalExt_iff {Ω : Set E} {f : E → ℝ} :
    IsProper (canonicalExt Ω f) ↔ Ω.Nonempty := by
  refine ⟨fun hf ↦ ?_, fun hΩ ↦ canonicalExt_proper hΩ f⟩
  obtain ⟨x, hx⟩ := hf.2
  exact ⟨x, canonicalExt_ne_top_iff.mp hx⟩

end ProperAndExt

/-! ### Semicontinuity on a subset via open neighborhoods -/

section SemicontinuityBridge

variable {E : Type*} [TopologicalSpace E]

/-- Open-neighborhood characterization of lower semicontinuity within a subset `Ω`: `f` is lower
semicontinuous within `Ω` at `xbar` iff for every `ε > 0` there exists an open set `U` containing
`xbar` such that `f xbar - ε ≤ f x` for all `x ∈ Ω ∩ U`. -/
theorem lowerSemicontinuousWithinAt_iff_exists_isOpen {f : E → ℝ} {Ω : Set E} {xbar : E} :
    LowerSemicontinuousWithinAt f Ω xbar ↔
      ∀ ε > (0 : ℝ), ∃ U : Set E, IsOpen U ∧ xbar ∈ U ∧ ∀ x ∈ Ω ∩ U, f xbar - ε ≤ f x := by
  constructor
  · intro hlsc ε hε
    have hev : ∀ᶠ x in 𝓝[Ω] xbar, f xbar - ε < f x :=
      hlsc (f xbar - ε) (sub_lt_self (f xbar) hε)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨U, hUsub, hUopen, hUxbar⟩ := mem_nhds_iff.mp hev
    exact ⟨U, hUopen, hUxbar, fun x ⟨hxΩ, hxU⟩ ↦ (hUsub hxU hxΩ).le⟩
  · intro h y hy
    obtain ⟨U, hUopen, hUxbar, hU⟩ := h ((f xbar - y) / 2) (half_pos (sub_pos.mpr hy))
    rw [eventually_nhdsWithin_iff]
    refine Filter.mem_of_superset (hUopen.mem_nhds hUxbar) fun x hxU hxΩ ↦ ?_
    linarith [hU x ⟨hxΩ, hxU⟩]

/-- Open-neighborhood characterization of upper semicontinuity within a subset `Ω`: `f` is upper
semicontinuous within `Ω` at `xbar` iff for every `ε > 0` there exists an open set `U` containing
`xbar` such that `f x ≤ f xbar + ε` for all `x ∈ Ω ∩ U`. -/
theorem upperSemicontinuousWithinAt_iff_exists_isOpen {f : E → ℝ} {Ω : Set E} {xbar : E} :
    UpperSemicontinuousWithinAt f Ω xbar ↔
      ∀ ε > (0 : ℝ), ∃ U : Set E, IsOpen U ∧ xbar ∈ U ∧ ∀ x ∈ Ω ∩ U, f x ≤ f xbar + ε := by
  constructor
  · intro husc ε hε
    have hev : ∀ᶠ x in 𝓝[Ω] xbar, f x < f xbar + ε :=
      husc (f xbar + ε) (lt_add_of_pos_right (f xbar) hε)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨U, hUsub, hUopen, hUxbar⟩ := mem_nhds_iff.mp hev
    exact ⟨U, hUopen, hUxbar, fun x ⟨hxΩ, hxU⟩ ↦ (hUsub hxU hxΩ).le⟩
  · intro h y hy
    obtain ⟨U, hUopen, hUxbar, hU⟩ := h ((y - f xbar) / 2) (half_pos (sub_pos.mpr hy))
    rw [eventually_nhdsWithin_iff]
    refine Filter.mem_of_superset (hUopen.mem_nhds hUxbar) fun x hxU hxΩ ↦ ?_
    linarith [hU x ⟨hxΩ, hxU⟩]

end SemicontinuityBridge

/-! ### Strong quasiconvexity: domain convexity, canonical extension, and uniqueness -/

section StrongQuasiconvexPrelim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real function `f : E → EReal` is `γ`-strongly quasiconvex on `C : Set E` if
`0 ≤ γ`, its effective domain inside `C` is convex, and for all `x, y ∈ C` with `f x ≠ ⊤`,
`f y ≠ ⊤` and all `t ∈ [0, 1]`,
`f (t • y + (1 - t) • x) ≤ max (f y) (f x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)`.
-/
def IsStronglyQuasiconvexERealOn (γ : ℝ) (f : E → EReal) (C : Set E) : Prop :=
  0 ≤ γ ∧ Convex ℝ {x ∈ C | f x ≠ ⊤} ∧
    ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → f x ≠ ⊤ → f y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      f (t • y + (1 - t) • x) ≤
        max (f y) (f x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `IsStronglyQuasiconvexERealOn`. -/
theorem isStronglyQuasiconvexERealOn_def (γ : ℝ) (f : E → EReal) (C : Set E) :
    IsStronglyQuasiconvexERealOn γ f C =
      (0 ≤ γ ∧ Convex ℝ {x ∈ C | f x ≠ ⊤} ∧
        ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → f x ≠ ⊤ → f y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          f (t • y + (1 - t) • x) ≤
            max (f y) (f x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)) :=
  rfl

/-- Logical characterization of `IsStronglyQuasiconvexERealOn`. -/
theorem isStronglyQuasiconvexERealOn_iff {γ : ℝ} {f : E → EReal} {C : Set E} :
    IsStronglyQuasiconvexERealOn γ f C ↔
      0 ≤ γ ∧ Convex ℝ {x ∈ C | f x ≠ ⊤} ∧
        ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → f x ≠ ⊤ → f y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          f (t • y + (1 - t) • x) ≤
            max (f y) (f x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

private lemma sqc_ineq_closed_unit {f : E → EReal} {γ : ℝ}
    (hsqc : ∀ ⦃x y : E⦄, f x ≠ ⊤ → f y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      f ((1 - t) • x + t • y) ≤
        max (f x) (f y) - ((γ / 2 * (1 - t) * t * ‖x - y‖ ^ 2 : ℝ) : EReal))
    {x y : E} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (t • y + (1 - t) • x) ≤
      max (f y) (f x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have h := hsqc hx hy ht0' ht1'
  rw [add_comm ((1 - t) • x) (t • y), max_comm (f x) (f y)] at h
  have hmod : γ / 2 * (1 - t) * t * ‖x - y‖ ^ 2 = t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 := by
    ring
  rwa [← hmod]

/-- If a proper extended-real function `f : E → EReal` satisfies the `γ`-strong quasiconvexity
inequality on its effective domain (without pre-assuming domain convexity), then its effective
domain is nonempty and convex. -/
theorem convex_effectiveDomain_of_sqc_ineq {f : E → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hne : ∃ x, f x ≠ ⊤) {γ : ℝ} (hγ : 0 < γ)
    (hsqc : ∀ ⦃x y : E⦄, f x ≠ ⊤ → f y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      f ((1 - t) • x + t • y) ≤
        max (f x) (f y) - ((γ / 2 * (1 - t) * t * ‖x - y‖ ^ 2 : ℝ) : EReal)) :
    ({x | f x ≠ ⊤}).Nonempty ∧ Convex ℝ {x | f x ≠ ⊤} := by
  refine ⟨hne, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb0
  · rw [add_zero] at hab
    subst hab
    simpa using hx
  rcases eq_or_lt_of_le ha with rfl | ha0
  · rw [zero_add] at hab
    subst hab
    simpa using hy
  have ha_eq : a = 1 - b := by linarith
  have hb1 : b < 1 := by linarith
  have hle := hsqc hx hy hb0 hb1
  rw [← ha_eq] at hle
  have hnonneg : 0 ≤ γ / 2 * a * b * ‖x - y‖ ^ 2 := by positivity
  have hle_max : f (a • x + b • y) ≤ max (f x) (f y) := by
    refine hle.trans ?_
    rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hy (hbot y),
      ← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  exact ne_top_of_le_ne_top (max_ne_top hx hy) hle_max

/-- Version of `convex_effectiveDomain_of_sqc_ineq` stated with `IsProper` and `effectiveDomain`. -/
theorem IsProper.convex_effectiveDomain_of_sqc_ineq {f : E → EReal}
    (hf : IsProper f) {γ : ℝ} (hγ : 0 < γ)
    (hsqc : ∀ ⦃x y : E⦄, f x ≠ ⊤ → f y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      f ((1 - t) • x + t • y) ≤
        max (f x) (f y) - ((γ / 2 * (1 - t) * t * ‖x - y‖ ^ 2 : ℝ) : EReal)) :
    (effectiveDomain f).Nonempty ∧ Convex ℝ (effectiveDomain f) := by
  rw [effectiveDomain_eq_setOf_ne_top]
  exact Papers.arxiv_2512_03934.convex_effectiveDomain_of_sqc_ineq hf.1 hf.2 hγ hsqc

/-- A proper-below extended-real function satisfying the raw `(0, 1)` strong quasiconvexity
inequality on its effective domain with `γ > 0` satisfies
`IsStronglyQuasiconvexERealOn γ f Set.univ`. -/
theorem isStronglyQuasiconvexERealOn_univ_of_sqc_ineq {f : E → EReal}
    (hbot : ∀ x, f x ≠ ⊥) {γ : ℝ} (hγ : 0 < γ)
    (hsqc : ∀ ⦃x y : E⦄, f x ≠ ⊤ → f y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      f ((1 - t) • x + t • y) ≤
        max (f x) (f y) - ((γ / 2 * (1 - t) * t * ‖x - y‖ ^ 2 : ℝ) : EReal)) :
    IsStronglyQuasiconvexERealOn γ f Set.univ := by
  have hconv : Convex ℝ {x ∈ (Set.univ : Set E) | f x ≠ ⊤} := by
    have hdom : {x ∈ (Set.univ : Set E) | f x ≠ ⊤} = {x | f x ≠ ⊤} := by ext x; simp
    rw [hdom]
    by_cases hne : ∃ x, f x ≠ ⊤
    · exact (convex_effectiveDomain_of_sqc_ineq hbot hne hγ hsqc).2
    · push Not at hne
      have hempty : {x : E | f x ≠ ⊤} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hx (hne x)
      rw [hempty]
      exact convex_empty
  refine ⟨hγ.le, hconv, fun x y _ _ hxt hyt t ht0 ht1 ↦ ?_⟩
  exact sqc_ineq_closed_unit hsqc hxt hyt ht0 ht1

/-- Equivalence between `IsStronglyQuasiconvexERealOn γ (canonicalExt Ω f) Set.univ` and
`StrongQuasiconvexOn Ω γ f` for `0 ≤ γ`. -/
theorem isStronglyQuasiconvexERealOn_canonicalExt_iff {Ω : Set E} {f : E → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) :
    IsStronglyQuasiconvexERealOn γ (canonicalExt Ω f) Set.univ ↔
      StrongQuasiconvexOn Ω γ f := by
  rw [isStronglyQuasiconvexERealOn_iff, strongQuasiconvexOn_def,
    uniformQuasiconvexOn_iff]
  have hdom : {x ∈ (Set.univ : Set E) | canonicalExt Ω f x ≠ ⊤} = Ω := by
    ext x
    simp [canonicalExt_ne_top_iff]
  rw [hdom]
  constructor
  · rintro ⟨_, hconv, hineq⟩
    refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have ha_eq : a = 1 - b := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hstep := hineq (Set.mem_univ x) (Set.mem_univ y)
      (canonicalExt_ne_top_iff.mpr hx) (canonicalExt_ne_top_iff.mpr hy) hb hb1
    have hcomb : b • y + (1 - b) • x = a • x + b • y := by rw [ha_eq, add_comm]
    have hmem : a • x + b • y ∈ Ω := hconv hx hy ha hb hab
    rw [hcomb, canonicalExt_of_mem hmem, canonicalExt_of_mem hy, canonicalExt_of_mem hx,
      ← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hstep
    have hmod : a * b * (γ / 2 * ‖x - y‖ ^ 2) = b * (1 - b) * (γ / 2) * ‖x - y‖ ^ 2 := by
      rw [ha_eq]; ring
    rwa [hmod, max_comm (f x) (f y)]
  · rintro ⟨hconv, hineq⟩
    refine ⟨hγ, hconv, fun x y _ _ hxt hyt t ht0 ht1 ↦ ?_⟩
    have hx : x ∈ Ω := canonicalExt_ne_top_iff.mp hxt
    have hy : y ∈ Ω := canonicalExt_ne_top_iff.mp hyt
    have hcomb : (1 - t) • x + t • y = t • y + (1 - t) • x := add_comm _ _
    have hmem : t • y + (1 - t) • x ∈ Ω := by
      rw [← hcomb]
      exact hconv hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hstep := hineq hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    rw [canonicalExt_of_mem hmem, canonicalExt_of_mem hy, canonicalExt_of_mem hx,
      ← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hmod : (1 - t) * t * (γ / 2 * ‖x - y‖ ^ 2) = t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 := by
      ring
    rwa [← hcomb, max_comm (f y) (f x), ← hmod]

/-- Specialization of `isStronglyQuasiconvexERealOn_canonicalExt_iff` to `Set.univ`. -/
theorem isStronglyQuasiconvexERealOn_canonicalExt_univ_iff {f : E → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    IsStronglyQuasiconvexERealOn γ (canonicalExt Set.univ f) Set.univ ↔
      StrongQuasiconvexOn Set.univ γ f :=
  isStronglyQuasiconvexERealOn_canonicalExt_iff hγ

/-- Every proper `γ`-strongly quasiconvex function on a convex subset `C ⊆ dom f` (`γ > 0`)
has at most one minimizer on `C`, without any lower semicontinuity or compactness assumption. -/
theorem unique_isMinOn_of_sqc {f : E → EReal} {C : Set E} {γ : ℝ}
    (hbot : ∀ x ∈ C, f x ≠ ⊥) (hdom : C ⊆ {x | f x ≠ ⊤}) (hC : Convex ℝ C) (hγ : 0 < γ)
    (hsqc : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      f ((1 - t) • x + t • y) ≤
        max (f x) (f y) - ((γ / 2 * (1 - t) * t * ‖x - y‖ ^ 2 : ℝ) : EReal))
    {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hminx : IsMinOn f C x) (hminy : IsMinOn f C y) : x = y := by
  by_contra hxy
  have ht0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) < 1 := by norm_num
  set z : E := (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y
  have hz : z ∈ C := hC hx hy (by norm_num) (by norm_num) (by norm_num)
  have hle := hsqc hx hy ht0 ht1
  have heq : f x = f y := le_antisymm (hminx hy) (hminy hx)
  rw [heq, max_self] at hle
  have hy_top : f y ≠ ⊤ := hdom hy
  have hy_bot : f y ≠ ⊥ := hbot y hy
  have hz_min : f y ≤ f z := hminy hz
  have hpos : 0 < γ / 2 * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
    have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    positivity
  have hlt : f z < f y := by
    refine hle.trans_lt ?_
    rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    linarith
  exact not_lt_of_ge hz_min hlt

/-- Every `IsStronglyQuasiconvexERealOn γ f C` function (`γ > 0`) that is proper on `C ⊆ dom f`
has at most one minimizer on `C`. -/
theorem unique_isMinOn_of_isStronglyQuasiconvexERealOn {f : E → EReal} {C : Set E} {γ : ℝ}
    (hbot : ∀ x ∈ C, f x ≠ ⊥) (hdom : C ⊆ {x | f x ≠ ⊤}) (hγ : 0 < γ)
    (hf : IsStronglyQuasiconvexERealOn γ f C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hminx : IsMinOn f C x) (hminy : IsMinOn f C y) : x = y := by
  have hC : Convex ℝ C := by
    have hset : {x ∈ C | f x ≠ ⊤} = C := Set.sep_eq_self_iff_mem_true.mpr fun _ hz ↦ hdom hz
    rw [← hset]
    exact hf.2.1
  refine unique_isMinOn_of_sqc hbot hdom hC hγ
    (fun {u v} hu hv {t} ht0 ht1 ↦ ?_) hx hy hminx hminy
  have h := hf.2.2 hu hv (hdom hu) (hdom hv) ht0.le ht1.le
  have hcomb : t • v + (1 - t) • u = (1 - t) • u + t • v := add_comm _ _
  have hmod : t * (1 - t) * (γ / 2) * ‖u - v‖ ^ 2 = γ / 2 * (1 - t) * t * ‖u - v‖ ^ 2 := by
    ring
  rwa [hcomb, max_comm (f v) (f u), hmod] at h

/-- Strong convexity of `f : E → ℝ` on `C` with modulus `γ ≥ 0` implies `γ`-strong
quasiconvexity of its canonical `+\infty` extension `canonicalExt C f`. -/
theorem isStronglyQuasiconvexERealOn_canonicalExt_of_strongConvexOn {C : Set E} {f : E → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hf : StrongConvexOn C γ f) :
    IsStronglyQuasiconvexERealOn γ (canonicalExt C f) Set.univ :=
  (isStronglyQuasiconvexERealOn_canonicalExt_iff hγ).mpr hf.strongQuasiconvexOn

end StrongQuasiconvexPrelim

/-! ### Example 1: Quadratic norm squared -/

section Example1

/-- Parallelogram/convex-combination identity for the squared norm in any real inner product
space: `‖(1 - t) • x + t • y‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (1 - t) * t * ‖x - y‖ ^ 2`.
-/
theorem norm_sq_convex_comb_eq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t : ℝ) :
    ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (1 - t) * t * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- The squared Euclidean norm `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)` is strongly convex on
`Set.univ` with modulus `γ = 2`. -/
theorem ex1_strongConvexOn (n : ℕ) :
    StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) 2 (fun x ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hid := norm_sq_convex_comb_eq x y b
  simp only [smul_eq_mul]
  linarith

/-- The squared Euclidean norm `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)` is strongly
quasiconvex on `Set.univ` with modulus `γ = 2`. -/
theorem ex1_strongQuasiconvexOn (n : ℕ) :
    StrongQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) 2 (fun x ↦ ‖x‖ ^ 2) :=
  (ex1_strongConvexOn n).strongQuasiconvexOn

/-- Extended-real `2`-strong quasiconvexity of `canonicalExt Set.univ (fun x ↦ ‖x‖ ^ 2)` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem ex1_isStronglyQuasiconvexERealOn (n : ℕ) :
    IsStronglyQuasiconvexERealOn 2
      (canonicalExt Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)) Set.univ :=
  (isStronglyQuasiconvexERealOn_canonicalExt_univ_iff (by norm_num)).mpr
    (ex1_strongQuasiconvexOn n)

end Example1

/-! ### Example 2: A nonconvex strongly quasiconvex function -/

section Example1a

/-- The radial nonconvex strongly quasiconvex test function
`x ↦ max (√‖x‖) (‖x‖ ^ 2 - k)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def ex1aFun (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (Real.sqrt ‖x‖) (‖x‖ ^ 2 - (k : ℝ))

/-- Definitional unfolding of `ex1aFun`. -/
theorem ex1aFun_def (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1aFun n k x = max (Real.sqrt ‖x‖) (‖x‖ ^ 2 - (k : ℝ)) :=
  rfl

/-- Evaluation formula for `ex1aFun`. -/
@[simp, grind =]
theorem ex1aFun_apply (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1aFun n k x = max (Real.sqrt ‖x‖) (‖x‖ ^ 2 - (k : ℝ)) :=
  rfl

/-- Equivalent power representation `max (‖x‖ ^ (1 / 2 : ℝ)) (‖x‖ ^ 2 - k)` of `ex1aFun`. -/
theorem ex1aFun_eq_rpow (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1aFun n k x = max (‖x‖ ^ (1 / 2 : ℝ)) (‖x‖ ^ 2 - (k : ℝ)) := by
  rw [ex1aFun_def, Real.sqrt_eq_rpow]

/-- Continuity of `ex1aFun n k` on `EuclideanSpace ℝ (Fin n)`. -/
theorem ex1aFun_continuous (n k : ℕ) : Continuous (ex1aFun n k) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ max (Real.sqrt ‖x‖) (‖x‖ ^ 2 - (k : ℝ))
  fun_prop

/-- Monotonicity of `ex1aFun n k` with respect to the Euclidean norm `‖x‖ ≤ ‖y‖`. -/
theorem ex1aFun_norm_mono (n k : ℕ) {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ ≤ ‖y‖) :
    ex1aFun n k x ≤ ex1aFun n k y := by
  simp only [ex1aFun_apply]
  refine max_le_max (Real.sqrt_le_sqrt hxy) ?_
  have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg y]
  linarith

private lemma exists_ex1a_crossover (k : ℕ) (hk : 0 < k) :
    ∃ r₀ : ℝ, 1 < r₀ ∧ r₀ ^ 2 - (k : ℝ) = Real.sqrt r₀ := by
  let h : ℝ → ℝ := fun r ↦ (r ^ 2 - (k : ℝ)) - Real.sqrt r
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : h 1 < 0 := by
    dsimp [h]
    norm_num
    linarith
  have h_top : 0 < h ((k : ℝ) + 2) := by
    dsimp [h]
    have hsqrt_le : Real.sqrt ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    nlinarith
  have hcont : ContinuousOn h (Set.Icc (1 : ℝ) ((k : ℝ) + 2)) := by
    dsimp [h]
    fun_prop
  have hle : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hle hcont ⟨h1.le, h_top.le⟩
  have hne : r₀ ≠ 1 := by
    rintro rfl
    linarith
  exact ⟨r₀, lt_of_le_of_ne hr₀_mem.1 (Ne.symm hne), sub_eq_zero.mp hr₀_eq⟩

private lemma sq_sub_le_sqrt_of_le {k : ℕ} (hk : 0 < k) {r₀ r : ℝ}
    (hr₀ : 1 < r₀) (heq : r₀ ^ 2 - (k : ℝ) = Real.sqrt r₀)
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    r ^ 2 - (k : ℝ) ≤ Real.sqrt r := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases le_or_gt r 1 with hr1 | hr1
  · have hsq : r ^ 2 ≤ 1 := by nlinarith
    have hsqrt : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    linarith
  · set u : ℝ := Real.sqrt r
    set u₀ : ℝ := Real.sqrt r₀
    have hu : 1 ≤ u := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hr1.le
    have hu₀ : 1 ≤ u₀ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hr₀.le
    have hu_le : u ≤ u₀ := Real.sqrt_le_sqrt hrr₀
    have hu_sq : u ^ 2 = r := Real.sq_sqrt hr0
    have hu₀_sq : u₀ ^ 2 = r₀ := Real.sq_sqrt (by linarith)
    have hr_sq : r ^ 2 = u ^ 4 := by rw [← hu_sq]; ring
    have hr₀_sq : r₀ ^ 2 = u₀ ^ 4 := by rw [← hu₀_sq]; ring
    have hfactor : (r ^ 2 - (k : ℝ) - Real.sqrt r) - (r₀ ^ 2 - (k : ℝ) - Real.sqrt r₀) =
        (u - u₀) * (u ^ 3 + u ^ 2 * u₀ + u * u₀ ^ 2 + u₀ ^ 3 - 1) := by
      rw [hr_sq, hr₀_sq]
      change (u ^ 4 - (k : ℝ) - u) - (u₀ ^ 4 - (k : ℝ) - u₀) = _
      ring
    have hpos : 0 < u ^ 3 + u ^ 2 * u₀ + u * u₀ ^ 2 + u₀ ^ 3 - 1 := by
      have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
      have hu₀3 : 1 ≤ u₀ ^ 3 := one_le_pow₀ hu₀
      have h1 : 0 ≤ u ^ 2 * u₀ := by positivity
      have h2 : 0 ≤ u * u₀ ^ 2 := by positivity
      linarith
    have hnonpos : (u - u₀) * (u ^ 3 + u ^ 2 * u₀ + u * u₀ ^ 2 + u₀ ^ 3 - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu_le) hpos.le
    linarith [hfactor, hnonpos, heq]

private lemma sqrt_le_sq_sub_of_le {k : ℕ} {r₀ r : ℝ}
    (hr₀ : 1 < r₀) (heq : r₀ ^ 2 - (k : ℝ) = Real.sqrt r₀) (hr₀r : r₀ ≤ r) :
    Real.sqrt r ≤ r ^ 2 - (k : ℝ) := by
  set u : ℝ := Real.sqrt r
  set u₀ : ℝ := Real.sqrt r₀
  have hu : 1 ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hr₀.le.trans hr₀r)
  have hu₀ : 1 ≤ u₀ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hr₀.le
  have hu₀_le : u₀ ≤ u := Real.sqrt_le_sqrt hr₀r
  have hu_sq : u ^ 2 = r := Real.sq_sqrt (by linarith)
  have hu₀_sq : u₀ ^ 2 = r₀ := Real.sq_sqrt (by linarith)
  have hr_sq : r ^ 2 = u ^ 4 := by rw [← hu_sq]; ring
  have hr₀_sq : r₀ ^ 2 = u₀ ^ 4 := by rw [← hu₀_sq]; ring
  have hfactor : (r ^ 2 - (k : ℝ) - Real.sqrt r) - (r₀ ^ 2 - (k : ℝ) - Real.sqrt r₀) =
      (u - u₀) * (u ^ 3 + u ^ 2 * u₀ + u * u₀ ^ 2 + u₀ ^ 3 - 1) := by
    rw [hr_sq, hr₀_sq]
    change (u ^ 4 - (k : ℝ) - u) - (u₀ ^ 4 - (k : ℝ) - u₀) = _
    ring
  have hpos : 0 < u ^ 3 + u ^ 2 * u₀ + u * u₀ ^ 2 + u₀ ^ 3 - 1 := by
    have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    have hu₀3 : 1 ≤ u₀ ^ 3 := one_le_pow₀ hu₀
    have h1 : 0 ≤ u ^ 2 * u₀ := by positivity
    have h2 : 0 ≤ u * u₀ ^ 2 := by positivity
    linarith
  have hnonneg : 0 ≤ (u - u₀) * (u ^ 3 + u ^ 2 * u₀ + u * u₀ ^ 2 + u₀ ^ 3 - 1) :=
    mul_nonneg (sub_nonneg.mpr hu₀_le) hpos.le
  linarith [hfactor, hnonneg, heq]

private lemma sqrt_le_sqrt_sub_mul_sq_sub {u M r₀ : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hM0 : 0 < M) (hMr₀ : M ≤ r₀) :
    Real.sqrt u ≤ Real.sqrt M - (1 / (4 * r₀ * Real.sqrt r₀)) * (M ^ 2 - u ^ 2) := by
  set a : ℝ := Real.sqrt u
  set b : ℝ := Real.sqrt M
  have ha0 : 0 ≤ a := Real.sqrt_nonneg u
  have hb0 : 0 < b := Real.sqrt_pos.mpr hM0
  have ha_sq : a ^ 2 = u := Real.sq_sqrt hu0
  have hb_sq : b ^ 2 = M := Real.sq_sqrt hM0.le
  have hu_sq : u ^ 2 = a ^ 4 := by rw [← ha_sq]; ring
  have hM_sq : M ^ 2 = b ^ 4 := by rw [← hb_sq]; ring
  have hid : 4 * b ^ 3 * (b - a) - (b ^ 4 - a ^ 4) =
      (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by ring
  have hrhs : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
  have hbound : M ^ 2 - u ^ 2 ≤ 4 * (M * Real.sqrt M) * (b - a) := by
    have hb3 : b ^ 3 = M * Real.sqrt M := by
      calc b ^ 3 = b ^ 2 * b := by ring
        _ = M * Real.sqrt M := by rw [hb_sq]
    rw [hu_sq, hM_sq, ← hb3]
    linarith
  have hM_sqrt_pos : 0 < 4 * (M * Real.sqrt M) := by positivity
  have hdiv : (1 / (4 * (M * Real.sqrt M))) * (M ^ 2 - u ^ 2) ≤ b - a := by
    rw [one_div, inv_mul_le_iff₀ hM_sqrt_pos]
    linarith
  have hr₀_pos : 0 < r₀ := hM0.trans_le hMr₀
  have hsqrt_r₀ : Real.sqrt M ≤ Real.sqrt r₀ := Real.sqrt_le_sqrt hMr₀
  have hprod_le : 4 * (M * Real.sqrt M) ≤ 4 * r₀ * Real.sqrt r₀ := by
    have h1 : M * Real.sqrt M ≤ r₀ * Real.sqrt r₀ :=
      mul_le_mul hMr₀ hsqrt_r₀ (Real.sqrt_nonneg M) hr₀_pos.le
    linarith
  have hinv_le : 1 / (4 * r₀ * Real.sqrt r₀) ≤ 1 / (4 * (M * Real.sqrt M)) :=
    one_div_le_one_div_of_le hM_sqrt_pos hprod_le
  have hsq_nonneg : 0 ≤ M ^ 2 - u ^ 2 := by nlinarith
  have hmul_le : (1 / (4 * r₀ * Real.sqrt r₀)) * (M ^ 2 - u ^ 2) ≤
      (1 / (4 * (M * Real.sqrt M))) * (M ^ 2 - u ^ 2) :=
    mul_le_mul_of_nonneg_right hinv_le hsq_nonneg
  linarith

private lemma ex1a_ordered_ineq {n k : ℕ} (hk : 0 < k) {r₀ : ℝ}
    (hr₀ : 1 < r₀) (heq : r₀ ^ 2 - (k : ℝ) = Real.sqrt r₀)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ ≤ ‖y‖) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ex1aFun n k ((1 - t) • x + t • y) ≤
      ex1aFun n k y - (1 / (4 * r₀ * Real.sqrt r₀)) * (t * (1 - t) * ‖x - y‖ ^ 2) := by
  set z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • y
  set s : ℝ := t * (1 - t) * ‖x - y‖ ^ 2
  set c : ℝ := 1 / (4 * r₀ * Real.sqrt r₀)
  have hc_pos : 0 < c := by
    have hsqrt_pos : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hc_le : c ≤ 1 := by
    have hsqrt_ge : 1 ≤ Real.sqrt r₀ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hr₀.le
    have hden : 1 ≤ 4 * r₀ * Real.sqrt r₀ := by nlinarith
    exact div_le_one_of_le₀ hden (by positivity)
  have hs_nonneg : 0 ≤ s := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    positivity
  have hz_sq : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 - s := by
    have hid := norm_sq_convex_comb_eq x y t
    have hxy_sq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
    have hconv : (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      calc (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2
          ≤ (1 - t) * ‖y‖ ^ 2 + t * ‖y‖ ^ 2 := by gcongr
        _ = ‖y‖ ^ 2 := by ring
    change ‖z‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (1 - t) * t * ‖x - y‖ ^ 2 at hid
    have hs_eq : (1 - t) * t * ‖x - y‖ ^ 2 = s := by dsimp [s]; ring
    linarith
  have hz_le_y : ‖z‖ ≤ ‖y‖ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith
    nlinarith [norm_nonneg z, norm_nonneg y]
  rcases le_or_gt ‖y‖ r₀ with hy_le | hy_gt
  · have hz_le : ‖z‖ ≤ r₀ := hz_le_y.trans hy_le
    have hfz : ex1aFun n k z = Real.sqrt ‖z‖ := by
      rw [ex1aFun_apply, max_eq_left (sq_sub_le_sqrt_of_le hk hr₀ heq (norm_nonneg z) hz_le)]
    have hfy : ex1aFun n k y = Real.sqrt ‖y‖ := by
      rw [ex1aFun_apply, max_eq_left (sq_sub_le_sqrt_of_le hk hr₀ heq (norm_nonneg y) hy_le)]
    rw [hfz, hfy]
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
    · have hz0 : ‖z‖ = 0 := le_antisymm (hz_le_y.trans hy0.symm.le) (norm_nonneg z)
      have hs0 : s = 0 := by
        rw [← hy0, hz0] at hz_sq
        norm_num at hz_sq
        linarith
      rw [← hy0, hz0, hs0]
      simp
    · have hsqrt := sqrt_le_sqrt_sub_mul_sq_sub (norm_nonneg z) hz_le_y hy_pos hy_le
      have hcs : c * s ≤ c * (‖y‖ ^ 2 - ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      linarith
  · have hfy : ex1aFun n k y = ‖y‖ ^ 2 - (k : ℝ) := by
      rw [ex1aFun_apply, max_eq_right (sqrt_le_sq_sub_of_le hr₀ heq hy_gt.le)]
    rw [hfy]
    rcases lt_or_ge r₀ ‖z‖ with hz_gt | hz_le
    · have hfz : ex1aFun n k z = ‖z‖ ^ 2 - (k : ℝ) := by
        rw [ex1aFun_apply, max_eq_right (sqrt_le_sq_sub_of_le hr₀ heq hz_gt.le)]
      rw [hfz]
      have hcs : c * s ≤ s := mul_le_of_le_one_left hs_nonneg hc_le
      linarith
    · have hfz : ex1aFun n k z = Real.sqrt ‖z‖ := by
        rw [ex1aFun_apply, max_eq_left (sq_sub_le_sqrt_of_le hk hr₀ heq (norm_nonneg z) hz_le)]
      rw [hfz]
      have hsqrt := sqrt_le_sqrt_sub_mul_sq_sub (norm_nonneg z) hz_le (by linarith) le_rfl
      have hr₀_lt_y : r₀ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
      have hc_diff : c * (‖y‖ ^ 2 - r₀ ^ 2) ≤ ‖y‖ ^ 2 - r₀ ^ 2 :=
        mul_le_of_le_one_left (sub_nonneg.mpr hr₀_lt_y) hc_le
      have hcs : c * s ≤ c * (‖y‖ ^ 2 - ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      linarith [heq]

/-- For every positive natural number `k` and every dimension `n`, `ex1aFun n k` is strongly
quasiconvex on `Set.univ` for some modulus `γ > 0`. -/
theorem ex1a_strongQuasiconvexOn (n k : ℕ) (hk : 0 < k) :
    ∃ γ > 0, StrongQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) γ (ex1aFun n k) := by
  obtain ⟨r₀, hr₀, heq⟩ := exists_ex1a_crossover k hk
  refine ⟨1 / (2 * r₀ * Real.sqrt r₀), ?_, ?_⟩
  · have hsqrt_pos : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr (by linarith)
    positivity
  · rw [strongQuasiconvexOn_iff]
    refine ⟨convex_univ, fun x _ y _ t ht0 ht1 ↦ ?_⟩
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [hpt]
    have hhalf : (1 / (2 * r₀ * Real.sqrt r₀)) / 2 = 1 / (4 * r₀ * Real.sqrt r₀) := by ring
    rw [hhalf]
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [max_eq_right (ex1aFun_norm_mono n k hxy), norm_sub_rev y x]
      have hineq := ex1a_ordered_ineq hk hr₀ heq hxy ht0 ht1
      linarith [hineq]
    · have hpt' : (1 - t) • x + t • y = (1 - (1 - t)) • y + (1 - t) • x := by module
      rw [hpt', max_eq_left (ex1aFun_norm_mono n k hyx)]
      have hineq := ex1a_ordered_ineq hk hr₀ heq hyx (sub_nonneg.mpr ht1) (by linarith)
      have hmod : t * (1 - t) * ‖y - x‖ ^ 2 = (1 - t) * (1 - (1 - t)) * ‖y - x‖ ^ 2 := by ring
      linarith [hineq, hmod]

/-- For `n ≥ 1` and `k ≥ 1`, `ex1aFun n k` is not convex on `Set.univ`. -/
theorem ex1a_not_convexOn (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 0 < k) :
    ¬ ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (ex1aFun n k) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [PiLp.norm_single]
    norm_num
  have hmid_norm : ‖((1 / 4 : ℝ) • e₀)‖ = 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm]
    norm_num
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h0 : ex1aFun n k 0 = 0 := by simp [ex1aFun_apply]
  have h1 : ex1aFun n k e₀ = 1 := by
    rw [ex1aFun_apply, he₀_norm]
    norm_num
  have hmid : ex1aFun n k ((3 / 4 : ℝ) • 0 + (1 / 4 : ℝ) • e₀) = 1 / 2 := by
    rw [smul_zero, zero_add, ex1aFun_apply, hmid_norm]
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    exact max_eq_left (by linarith)
  have hineq := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (Set.mem_univ e₀)
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  rw [hmid, h0, h1, smul_eq_mul, smul_eq_mul] at hineq
  norm_num at hineq

/-- Consequently, for `n ≥ 1` and `k ≥ 1`, `ex1aFun n k` is not `m`-strongly convex on `Set.univ`
for any `m ≥ 0`. -/
theorem ex1a_not_strongConvexOn (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 0 < k)
    {m : ℝ} (hm : 0 ≤ m) :
    ¬ StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) m (ex1aFun n k) := by
  intro hsc
  have hm_fun : (0 : ℝ → ℝ) ≤ fun r ↦ m / 2 * r ^ 2 := fun r ↦ by positivity
  exact ex1a_not_convexOn n hn k hk (hsc.convexOn hm_fun)

end Example1a

end Papers.arxiv_2512_03934
