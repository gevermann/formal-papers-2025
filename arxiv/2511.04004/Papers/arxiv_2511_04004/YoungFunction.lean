module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hukmashabiyya Ariq Gumilar, Al Azhary
   Masta, Siti Fatimah, "Generalized Discrete Orlicz-Morrey Spaces", arXiv:2511.04004,
   https://arxiv.org/abs/2511.04004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convexity, $s$-Convexity, Young Functions, $s$-Young Functions, and Inverses

This module formalizes the preliminary function theory for generalized discrete Orlicz-Morrey
spaces on $[0, \infty)$: $s$-convex functions for $s \in (0, 1]$, the implication from convexity at
$0$ to $s$-convexity, Young functions and their bridge to `MusielakOrliczSeq.OrliczFun`,
$s$-Young functions, monotonicity and scaling inequalities, and the right-continuous generalized
inverse $\Phi_s^{-1}(x) = \inf \{r \ge 0 \mid \Phi_s(r) > x\}$.

## Main declarations

* `Papers.arxiv_2511_04004.IsSConvexOn`: predicate for $s$-convexity on $[0, \infty)$.
* `Papers.arxiv_2511_04004.isSConvexOn_of_convexOn`: every nonnegative convex function on
  $[0, \infty)$ vanishing at $0$ is $s$-convex for all $s \in (0, 1]$.
* `Papers.arxiv_2511_04004.IsYoungFunction`,
  `Papers.arxiv_2511_04004.isYoungFunction_iff_isOrliczFunction`,
  `Papers.arxiv_2511_04004.IsSYoungFunction`: predicates for Young functions and $s$-Young
  functions on $[0, \infty)$, with bridges to `MusielakOrliczSeq.OrliczFun` and specialization
  from Young to $s$-Young functions.
* `Papers.arxiv_2511_04004.IsSYoungFunction.map_mul_le`,
  `Papers.arxiv_2511_04004.IsSYoungFunction.monotoneOn_div_rpow`,
  `Papers.arxiv_2511_04004.IsSYoungFunction.strictMonoOn`,
  `Papers.arxiv_2511_04004.IsSYoungFunction.monotoneOn`: scaling and monotonicity properties of
  $s$-Young functions.
* `Papers.arxiv_2511_04004.sYoungInv`,
  `Papers.arxiv_2511_04004.IsSYoungFunction.sYoungInv_zero`,
  `Papers.arxiv_2511_04004.IsSYoungFunction.monotoneOn_sYoungInv`,
  `Papers.arxiv_2511_04004.IsSYoungFunction.apply_sYoungInv_le`,
  `Papers.arxiv_2511_04004.IsSYoungFunction.le_sYoungInv_apply`: the inverse $\Phi_s^{-1}$ and
  its order and inversion properties.
* `Papers.arxiv_2511_04004.isYoungFunction_rpow_of_one_le`,
  `Papers.arxiv_2511_04004.isSYoungFunction_rpow_of_pos_le_one`,
  `Papers.arxiv_2511_04004.not_isSYoungFunction_zero`: power-function witnesses and
  non-tautology witness.

## Source correspondence

* `Template.tex` (Section 2, `arXiv:2511.04004`):
  - Definition 2.1 (`Template.tex:92-97`): `ConvexOn ℝ I Φ`.
  - Definition 2.2 (`Template.tex:99-105`): `IsSConvexOn`.
  - Lemma 2.3 (`Template.tex:107-109`): `isSConvexOn_of_convexOn`.
  - Definition 2.4 (`Template.tex:111-119`): `IsYoungFunction` (and `OrliczFun` bridge).
  - Definition 2.5 (`Template.tex:121-129`): `IsSYoungFunction` (incorporating the standing
    strict-positivity condition $\Phi_s(t) > 0$ for $t > 0$ from Section 1, `Template.tex:85`).
  - Lemma 2.6 (`Template.tex:131-138`): `IsSYoungFunction.map_mul_le`,
    `IsSYoungFunction.monotoneOn_div_rpow`, `IsSYoungFunction.monotoneOn` (and `strictMonoOn`).
  - Definition 2.7 (`Template.tex:140-145`): `sYoungInv`.
  - Lemma 2.8 (`Template.tex:147-154`): `IsSYoungFunction.sYoungInv_zero`,
    `IsSYoungFunction.monotoneOn_sYoungInv`, `IsSYoungFunction.apply_sYoungInv_le`,
    `IsSYoungFunction.le_sYoungInv_apply`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_04004

open Filter PaperLib Set Topology

/-! ### $s$-Convexity and Lemma 2.3 -/

/-- A function `Φ : ℝ → ℝ` is `$s$-convex` on `[0, ∞)` (for `s ∈ (0, 1]`) if
`Φ (a * x + b * y) ≤ a ^ s * Φ x + b ^ s * Φ y` whenever `x, y ≥ 0`, `a, b ≥ 0`, and
`a ^ s + b ^ s = 1`. -/
def IsSConvexOn (s : ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a ^ s + b ^ s = 1 →
    Φ (a * x + b * y) ≤ a ^ s * Φ x + b ^ s * Φ y

theorem isSConvexOn_def (s : ℝ) (Φ : ℝ → ℝ) :
    IsSConvexOn s Φ =
      (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a ^ s + b ^ s = 1 →
        Φ (a * x + b * y) ≤ a ^ s * Φ x + b ^ s * Φ y) :=
  rfl

@[simp, grind =]
theorem isSConvexOn_iff (s : ℝ) (Φ : ℝ → ℝ) :
    IsSConvexOn s Φ ↔
      ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a ^ s + b ^ s = 1 →
        Φ (a * x + b * y) ≤ a ^ s * Φ x + b ^ s * Φ y :=
  Iff.rfl

private lemma self_le_rpow_of_mem_Icc {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ t ^ s := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [hs0.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge htpos ht1 hs1

/-- Every nonnegative convex function on `[0, ∞)` vanishing at `0` is `$s$-convex` on `[0, ∞)`
for every `s ∈ (0, 1]`. -/
theorem isSConvexOn_of_convexOn {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {Φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) Φ) (hnn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ Φ t) (h0 : Φ 0 = 0) :
    IsSConvexOn s Φ := by
  intro x y hx hy a b ha hb hab
  have has_le1 : a ^ s ≤ 1 := by linarith [Real.rpow_nonneg hb s]
  have hbs_le1 : b ^ s ≤ 1 := by linarith [Real.rpow_nonneg ha s]
  have ha1 : a ≤ 1 := by
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge has_le1 (Real.one_lt_rpow hlt hs0)
  have hb1 : b ≤ 1 := by
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hbs_le1 (Real.one_lt_rpow hlt hs0)
  have ha_le : a ≤ a ^ s := self_le_rpow_of_mem_Icc hs0 hs1 ha ha1
  have hb_le : b ≤ b ^ s := self_le_rpow_of_mem_Icc hs0 hs1 hb hb1
  set σ : ℝ := a + b
  have hσ_le1 : σ ≤ 1 := by linarith
  have hσ_pos : 0 < σ := by
    refine lt_of_le_of_ne (add_nonneg ha hb) fun hσ0 ↦ ?_
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, hs0.ne'] at hab
  have hcomb : a * x + b * y = σ * ((a / σ) * x + (b / σ) * y) := by
    field_simp [hσ_pos.ne']
  have hpt_nonneg : 0 ≤ (a / σ) * x + (b / σ) * y := by positivity
  have hstar : Φ (σ * ((a / σ) * x + (b / σ) * y)) ≤ σ * Φ ((a / σ) * x + (b / σ) * y) := by
    have hc := hconv.2 (mem_Ici.2 hpt_nonneg) (mem_Ici.2 le_rfl) (le_of_lt hσ_pos)
      (sub_nonneg.2 hσ_le1) (add_sub_cancel σ 1)
    simpa only [smul_eq_mul, mul_zero, h0, add_zero] using hc
  have hinner : Φ ((a / σ) * x + (b / σ) * y) ≤ (a / σ) * Φ x + (b / σ) * Φ y := by
    have hc := hconv.2 (mem_Ici.2 hx) (mem_Ici.2 hy) (div_nonneg ha hσ_pos.le)
      (div_nonneg hb hσ_pos.le) (by rw [← add_div, div_self hσ_pos.ne'])
    simpa only [smul_eq_mul] using hc
  calc Φ (a * x + b * y)
      = Φ (σ * ((a / σ) * x + (b / σ) * y)) := by rw [hcomb]
    _ ≤ σ * Φ ((a / σ) * x + (b / σ) * y) := hstar
    _ ≤ σ * ((a / σ) * Φ x + (b / σ) * Φ y) :=
        mul_le_mul_of_nonneg_left hinner hσ_pos.le
    _ = a * Φ x + b * Φ y := by field_simp [hσ_pos.ne']
    _ ≤ a ^ s * Φ x + b ^ s * Φ y :=
        add_le_add (mul_le_mul_of_nonneg_right ha_le (hnn hx))
          (mul_le_mul_of_nonneg_right hb_le (hnn hy))

/-! ### Young Functions and $s$-Young Functions -/

/-- A function `Φ : ℝ → ℝ` is a *Young function* on `[0, ∞)` if it is convex and continuous on
`[0, ∞)`, vanishes at `0`, is strictly positive on `(0, ∞)`, and diverges to `+∞` at `+∞`. -/
def IsYoungFunction (Φ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Ici 0) Φ ∧ ContinuousOn Φ (Ici 0) ∧ Φ 0 = 0 ∧
    (∀ ⦃t : ℝ⦄, 0 < t → 0 < Φ t) ∧ Tendsto Φ atTop atTop

theorem isYoungFunction_def (Φ : ℝ → ℝ) :
    IsYoungFunction Φ =
      (ConvexOn ℝ (Ici 0) Φ ∧ ContinuousOn Φ (Ici 0) ∧ Φ 0 = 0 ∧
        (∀ ⦃t : ℝ⦄, 0 < t → 0 < Φ t) ∧ Tendsto Φ atTop atTop) :=
  rfl

@[simp, grind =]
theorem isYoungFunction_iff (Φ : ℝ → ℝ) :
    IsYoungFunction Φ ↔
      ConvexOn ℝ (Ici 0) Φ ∧ ContinuousOn Φ (Ici 0) ∧ Φ 0 = 0 ∧
        (∀ ⦃t : ℝ⦄, 0 < t → 0 < Φ t) ∧ Tendsto Φ atTop atTop :=
  Iff.rfl

/-- Every canonical `MusielakOrliczSeq.OrliczFun` satisfies `IsYoungFunction`. -/
theorem IsYoungFunction.ofOrliczFun (Φ : MusielakOrliczSeq.OrliczFun) : IsYoungFunction Φ :=
  ⟨Φ.convexOn, Φ.continuousOn, Φ.map_zero, fun _ ht ↦ Φ.pos_of_pos ht, Φ.tendsto_atTop⟩

/-- Convert an `IsYoungFunction` into a bundled `MusielakOrliczSeq.OrliczFun`. -/
def IsYoungFunction.toOrliczFun {Φ : ℝ → ℝ} (hΦ : IsYoungFunction Φ) :
    MusielakOrliczSeq.OrliczFun where
  toFun := Φ
  continuousOn' := hΦ.2.1
  convexOn' := hΦ.1
  map_zero' := hΦ.2.2.1
  pos_of_pos' ht := hΦ.2.2.2.1 ht

@[simp]
theorem IsYoungFunction.toOrliczFun_apply {Φ : ℝ → ℝ} (hΦ : IsYoungFunction Φ) (t : ℝ) :
    hΦ.toOrliczFun t = Φ t :=
  rfl

/-- `IsYoungFunction` coincides with the canonical `MusielakOrliczSeq.IsOrliczFunction`
predicate on `ℝ → ℝ`. -/
theorem isYoungFunction_iff_isOrliczFunction (Φ : ℝ → ℝ) :
    IsYoungFunction Φ ↔ MusielakOrliczSeq.IsOrliczFunction Φ :=
  ⟨fun hΦ ↦ hΦ.toOrliczFun.isOrliczFunction,
    fun hΦ ↦ IsYoungFunction.ofOrliczFun (MusielakOrliczSeq.OrliczFun.ofIsOrliczFunction Φ hΦ)⟩

/-- A function `Φ : ℝ → ℝ` is an *$s$-Young function* (for `s ∈ (0, 1]`) if it is `$s$-convex` and
continuous on `[0, ∞)`, vanishes at `0`, is strictly positive on `(0, ∞)`, and diverges to `+∞`
as `t → +∞`. -/
def IsSYoungFunction (s : ℝ) (Φ : ℝ → ℝ) : Prop :=
  0 < s ∧ s ≤ 1 ∧ IsSConvexOn s Φ ∧ ContinuousOn Φ (Ici 0) ∧ Φ 0 = 0 ∧
    (∀ ⦃t : ℝ⦄, 0 < t → 0 < Φ t) ∧ Tendsto Φ atTop atTop

theorem isSYoungFunction_def (s : ℝ) (Φ : ℝ → ℝ) :
    IsSYoungFunction s Φ =
      (0 < s ∧ s ≤ 1 ∧ IsSConvexOn s Φ ∧ ContinuousOn Φ (Ici 0) ∧ Φ 0 = 0 ∧
        (∀ ⦃t : ℝ⦄, 0 < t → 0 < Φ t) ∧ Tendsto Φ atTop atTop) :=
  rfl

@[simp, grind =]
theorem isSYoungFunction_iff (s : ℝ) (Φ : ℝ → ℝ) :
    IsSYoungFunction s Φ ↔
      0 < s ∧ s ≤ 1 ∧ IsSConvexOn s Φ ∧ ContinuousOn Φ (Ici 0) ∧ Φ 0 = 0 ∧
        (∀ ⦃t : ℝ⦄, 0 < t → 0 < Φ t) ∧ Tendsto Φ atTop atTop :=
  Iff.rfl

/-- Every Young function is an `$s$-Young function` for every `s ∈ (0, 1]`. -/
theorem IsYoungFunction.isSYoungFunction {Φ : ℝ → ℝ} (hΦ : IsYoungFunction Φ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) : IsSYoungFunction s Φ := by
  have hnn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ Φ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp [hΦ.2.2.1]
    · exact (hΦ.2.2.2.1 htpos).le
  exact ⟨hs0, hs1, isSConvexOn_of_convexOn hs0 hs1 hΦ.1 hnn hΦ.2.2.1, hΦ.2.1, hΦ.2.2.1,
    hΦ.2.2.2.1, hΦ.2.2.2.2⟩

/-- In particular, every Young function is a `1`-Young function. -/
theorem IsYoungFunction.isSYoungFunction_one {Φ : ℝ → ℝ} (hΦ : IsYoungFunction Φ) :
    IsSYoungFunction 1 Φ :=
  hΦ.isSYoungFunction zero_lt_one le_rfl

/-! ### Analytic Properties of $s$-Young Functions (Lemma 2.6) -/

namespace IsSYoungFunction

variable {s : ℝ} {Φ : ℝ → ℝ}

theorem s_pos (hΦ : IsSYoungFunction s Φ) : 0 < s := hΦ.1
theorem s_le_one (hΦ : IsSYoungFunction s Φ) : s ≤ 1 := hΦ.2.1
theorem sConvexOn (hΦ : IsSYoungFunction s Φ) : IsSConvexOn s Φ := hΦ.2.2.1
theorem continuousOn (hΦ : IsSYoungFunction s Φ) : ContinuousOn Φ (Ici 0) := hΦ.2.2.2.1
theorem map_zero (hΦ : IsSYoungFunction s Φ) : Φ 0 = 0 := hΦ.2.2.2.2.1
theorem pos_of_pos (hΦ : IsSYoungFunction s Φ) {t : ℝ} (ht : 0 < t) : 0 < Φ t :=
  hΦ.2.2.2.2.2.1 ht
theorem tendsto_atTop (hΦ : IsSYoungFunction s Φ) : Tendsto Φ atTop atTop :=
  hΦ.2.2.2.2.2.2

/-- Nonnegativity of `Φ` on `[0, ∞)`. -/
theorem nonneg (hΦ : IsSYoungFunction s Φ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Φ t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [hΦ.map_zero]
  · exact (hΦ.pos_of_pos htpos).le

/-- On `[0, ∞)`, `Φ t = 0` if and only if `t = 0`. -/
theorem eq_zero_iff (hΦ : IsSYoungFunction s Φ) {t : ℝ} (ht : 0 ≤ t) : Φ t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, hΦ.map_zero]⟩
  by_contra hne
  exact (hΦ.pos_of_pos (lt_of_le_of_ne ht (Ne.symm hne))).ne' h

/-- Star-shaped `$s$-scaling`: `Φ (a * t) ≤ a ^ s * Φ t` for `t ≥ 0` and `0 ≤ a ≤ 1`. -/
theorem map_mul_le (hΦ : IsSYoungFunction s Φ) {t a : ℝ} (ht : 0 ≤ t) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : Φ (a * t) ≤ a ^ s * Φ t := by
  have has_le1 : a ^ s ≤ 1 := Real.rpow_le_one ha0 ha1 hΦ.s_pos.le
  set b : ℝ := (1 - a ^ s) ^ (1 / s)
  have hb0 : 0 ≤ b := Real.rpow_nonneg (sub_nonneg.2 has_le1) _
  have hab : a ^ s + b ^ s = 1 := by
    rw [← Real.rpow_mul (sub_nonneg.2 has_le1), one_div_mul_cancel hΦ.s_pos.ne', Real.rpow_one,
      add_sub_cancel]
  have hc := hΦ.sConvexOn ht le_rfl ha0 hb0 hab
  simpa only [mul_zero, add_zero, hΦ.map_zero] using hc

/-- Contractive division scaling: `Φ (t / c) ≤ Φ t / c ^ s` for `t ≥ 0` and `1 ≤ c`. -/
theorem map_div_le (hΦ : IsSYoungFunction s Φ) {t c : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c) :
    Φ (t / c) ≤ Φ t / c ^ s := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  rw [div_eq_inv_mul, div_eq_inv_mul, ← Real.inv_rpow hc0.le]
  exact hΦ.map_mul_le ht (inv_nonneg.2 hc0.le) (inv_le_one_of_one_le₀ hc)

/-- Monotonicity of `t ↦ Φ t / t ^ s` on `(0, ∞)`. -/
theorem monotoneOn_div_rpow (hΦ : IsSYoungFunction s Φ) :
    MonotoneOn (fun t : ℝ ↦ Φ t / t ^ s) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁_pos : 0 < t₁ := ht₁
  have ht₂_pos : 0 < t₂ := ht₂
  have ha0 : 0 ≤ t₁ / t₂ := div_nonneg ht₁_pos.le ht₂_pos.le
  have ha1 : t₁ / t₂ ≤ 1 := (div_le_one ht₂_pos).2 hle
  have hmul : Φ t₁ ≤ (t₁ / t₂) ^ s * Φ t₂ := by
    simpa only [div_mul_cancel₀ t₁ ht₂_pos.ne'] using hΦ.map_mul_le ht₂_pos.le ha0 ha1
  rw [Real.div_rpow ht₁_pos.le ht₂_pos.le] at hmul
  have ht₁s : 0 < t₁ ^ s := Real.rpow_pos_of_pos ht₁_pos s
  have ht₂s : 0 < t₂ ^ s := Real.rpow_pos_of_pos ht₂_pos s
  rw [div_le_div_iff₀ ht₁s ht₂s]
  have hmul' := mul_le_mul_of_nonneg_right hmul ht₂s.le
  have hcancel : t₁ ^ s / t₂ ^ s * Φ t₂ * t₂ ^ s = Φ t₂ * t₁ ^ s := by
    field_simp [ht₂s.ne']
  linarith

/-- Every `$s$-Young function` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn (hΦ : IsSYoungFunction s Φ) : StrictMonoOn Φ (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [hΦ.map_zero]
    exact hΦ.pos_of_pos hxy
  · have hypos : 0 < y := hxpos.trans hxy
    have hθ_lt : x / y < 1 := (div_lt_one hypos).2 hxy
    have hθs_lt : (x / y) ^ s < 1 := Real.rpow_lt_one (div_nonneg hx hypos.le) hθ_lt hΦ.s_pos
    have hle : Φ x ≤ (x / y) ^ s * Φ y := by
      simpa only [div_mul_cancel₀ x hypos.ne'] using
        hΦ.map_mul_le hypos.le (div_nonneg hx hypos.le) hθ_lt.le
    exact hle.trans_lt ((mul_lt_iff_lt_one_left (hΦ.pos_of_pos hypos)).2 hθs_lt)

/-- Every `$s$-Young function` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn (hΦ : IsSYoungFunction s Φ) : MonotoneOn Φ (Ici 0) :=
  hΦ.strictMonoOn.monotoneOn

/-- As `b → +∞`, `Φ (c / b) → 0` for any `c ≥ 0`. -/
theorem tendsto_div_atTop_zero (hΦ : IsSYoungFunction s Φ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun b : ℝ ↦ Φ (c / b)) atTop (𝓝 0) := by
  have hcont : ContinuousWithinAt Φ (Ici 0) 0 := hΦ.continuousOn 0 (mem_Ici.2 le_rfl)
  rw [ContinuousWithinAt, hΦ.map_zero] at hcont
  have hdiv : Tendsto (fun b : ℝ ↦ c / b) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_id)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hb ↦ div_nonneg hc hb)
  exact hcont.comp hdiv

end IsSYoungFunction

/-! ### Generalized Inverse $\Phi_s^{-1}$ and Lemma 2.8 -/

/-- The generalized right-continuous inverse `Φ⁻¹(x) = inf {r ≥ 0 | Φ r > x}` of an `$s$-Young`
function `Φ` for `x ≥ 0`. -/
noncomputable def sYoungInv (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ x < Φ r}

theorem sYoungInv_def (Φ : ℝ → ℝ) (x : ℝ) :
    sYoungInv Φ x = sInf {r : ℝ | 0 ≤ r ∧ x < Φ r} :=
  rfl

namespace IsSYoungFunction

variable {s : ℝ} {Φ : ℝ → ℝ}

private lemma exists_gt_apply (hΦ : IsSYoungFunction s Φ) (x : ℝ) :
    ∃ r ≥ 0, x < Φ r := by
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.1 hΦ.tendsto_atTop (x + 1)
  refine ⟨max 0 M, le_max_left 0 M, ?_⟩
  linarith [hM (max 0 M) (le_max_right 0 M)]

private lemma exists_apply_eq (hΦ : IsSYoungFunction s Φ) {y : ℝ} (hy : 0 ≤ y) :
    ∃ t ≥ 0, Φ t = y := by
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.1 hΦ.tendsto_atTop y
  have hM0 : 0 ≤ max 0 M := le_max_left 0 M
  have hmem : y ∈ Icc (Φ 0) (Φ (max 0 M)) :=
    ⟨by simpa [hΦ.map_zero] using hy, hM _ (le_max_right 0 M)⟩
  obtain ⟨t, ht, hft⟩ :=
    intermediate_value_Icc hM0 (hΦ.continuousOn.mono Icc_subset_Ici_self) hmem
  exact ⟨t, ht.1, hft⟩

/-- Nonnegativity of `sYoungInv Φ x` for every `x : ℝ`. -/
theorem sYoungInv_nonneg (hΦ : IsSYoungFunction s Φ) (x : ℝ) : 0 ≤ sYoungInv Φ x := by
  obtain ⟨r₀, hr₀, hxr₀⟩ := hΦ.exists_gt_apply x
  exact le_csInf ⟨r₀, hr₀, hxr₀⟩ fun _ hr ↦ hr.1

/-- `Φ⁻¹(0) = 0`. -/
theorem sYoungInv_zero (hΦ : IsSYoungFunction s Φ) : sYoungInv Φ 0 = 0 := by
  refine le_antisymm ?_ (hΦ.sYoungInv_nonneg 0)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact csInf_le ⟨0, fun _ hr ↦ hr.1⟩ ⟨hε.le, hΦ.pos_of_pos hε⟩

/-- `sYoungInv Φ` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_sYoungInv (hΦ : IsSYoungFunction s Φ) :
    MonotoneOn (sYoungInv Φ) (Ici 0) := by
  intro x _ y _ hxy
  obtain ⟨r₀, hr₀, hyr₀⟩ := hΦ.exists_gt_apply y
  exact csInf_le_csInf ⟨0, fun _ hr ↦ hr.1⟩ ⟨r₀, hr₀, hyr₀⟩
    fun r ⟨hr0, hyr⟩ ↦ ⟨hr0, lt_of_le_of_lt hxy hyr⟩

/-- Exact right-inverse identity: `Φ (sYoungInv Φ t) = t` for every `t ≥ 0`. -/
theorem apply_sYoungInv (hΦ : IsSYoungFunction s Φ) {t : ℝ} (ht : 0 ≤ t) :
    Φ (sYoungInv Φ t) = t := by
  obtain ⟨u₀, hu₀, hΦu₀⟩ := hΦ.exists_apply_eq ht
  have hinv_eq : sYoungInv Φ t = u₀ := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have huε_pos : 0 < u₀ + ε := add_pos_of_nonneg_of_pos hu₀ hε
      have hgt : t < Φ (u₀ + ε) := by
        rw [← hΦu₀]
        exact hΦ.strictMonoOn hu₀ huε_pos.le (lt_add_of_pos_right u₀ hε)
      exact csInf_le ⟨0, fun _ hr ↦ hr.1⟩ ⟨huε_pos.le, hgt⟩
    · obtain ⟨r₀, hr₀, htr₀⟩ := hΦ.exists_gt_apply t
      refine le_csInf ⟨r₀, hr₀, htr₀⟩ fun r ⟨hr0, htr⟩ ↦ ?_
      by_contra hlt
      push Not at hlt
      exact not_lt_of_gt htr (hΦu₀ ▸ hΦ.strictMonoOn hr0 hu₀ hlt)
  rw [hinv_eq, hΦu₀]

/-- Exact left-inverse identity: `sYoungInv Φ (Φ t) = t` for every `t ≥ 0`. -/
theorem sYoungInv_apply (hΦ : IsSYoungFunction s Φ) {t : ℝ} (ht : 0 ≤ t) :
    sYoungInv Φ (Φ t) = t :=
  hΦ.strictMonoOn.injOn (hΦ.sYoungInv_nonneg (Φ t)) ht (hΦ.apply_sYoungInv (hΦ.nonneg ht))

/-- Lower bound `Φ (sYoungInv Φ t) ≤ t` for every `t ≥ 0`. -/
theorem apply_sYoungInv_le (hΦ : IsSYoungFunction s Φ) {t : ℝ} (ht : 0 ≤ t) :
    Φ (sYoungInv Φ t) ≤ t :=
  (hΦ.apply_sYoungInv ht).le

/-- Upper bound `t ≤ sYoungInv Φ (Φ t)` for every `t ≥ 0`. -/
theorem le_sYoungInv_apply (hΦ : IsSYoungFunction s Φ) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ sYoungInv Φ (Φ t) :=
  (hΦ.sYoungInv_apply ht).ge

end IsSYoungFunction

/-! ### Power-Function Witnesses and Non-Tautology Witness -/

/-- For `1 ≤ p`, `t ↦ t ^ p` is a Young function on `[0, ∞)`. -/
theorem isYoungFunction_rpow_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    IsYoungFunction (fun t : ℝ ↦ t ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨convexOn_rpow hp, (Real.continuous_rpow_const hp0.le).continuousOn,
    Real.zero_rpow hp0.ne', fun _ ht ↦ Real.rpow_pos_of_pos ht p, ?_⟩
  exact tendsto_rpow_atTop hp0

private lemma rpow_add_le_add_rpow_of_pos_le_one {s u v : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : (u + v) ^ s ≤ u ^ s + v ^ s := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | huv
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, hs0.ne']
  · have hu_le : u / (u + v) ≤ (u / (u + v)) ^ s :=
      self_le_rpow_of_mem_Icc hs0 hs1 (div_nonneg hu huv.le) ((div_le_one huv).2 (by linarith))
    have hv_le : v / (u + v) ≤ (v / (u + v)) ^ s :=
      self_le_rpow_of_mem_Icc hs0 hs1 (div_nonneg hv huv.le) ((div_le_one huv).2 (by linarith))
    rw [Real.div_rpow hu huv.le] at hu_le
    rw [Real.div_rpow hv huv.le] at hv_le
    have hsum : (u + v) / (u + v) ≤ (u ^ s + v ^ s) / (u + v) ^ s := by
      rw [add_div, add_div]; exact add_le_add hu_le hv_le
    rw [div_self huv.ne'] at hsum
    exact (one_le_div (Real.rpow_pos_of_pos huv s)).1 hsum

/-- For `0 < s ≤ 1`, `t ↦ t ^ s` is an `$s$-Young function` on `[0, ∞)`. -/
theorem isSYoungFunction_rpow_of_pos_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsSYoungFunction s (fun t : ℝ ↦ t ^ s) := by
  refine ⟨hs0, hs1, ?_, (Real.continuous_rpow_const hs0.le).continuousOn,
    Real.zero_rpow hs0.ne', fun _ ht ↦ Real.rpow_pos_of_pos ht s, tendsto_rpow_atTop hs0⟩
  intro x y hx hy a b ha hb _
  have hsub : (a * x + b * y) ^ s ≤ (a * x) ^ s + (b * y) ^ s :=
    rpow_add_le_add_rpow_of_pos_le_one hs0 hs1 (mul_nonneg ha hx) (mul_nonneg hb hy)
  simpa only [Real.mul_rpow ha hx, Real.mul_rpow hb hy] using hsub

/-- Negative witness: the zero function is never an `$s$-Young function`. -/
theorem not_isSYoungFunction_zero (s : ℝ) : ¬ IsSYoungFunction s (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro hΦ
  exact lt_irrefl 0 (hΦ.pos_of_pos zero_lt_one)

end Papers.arxiv_2511_04004
