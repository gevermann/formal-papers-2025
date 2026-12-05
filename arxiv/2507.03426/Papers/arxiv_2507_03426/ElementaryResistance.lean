module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2507_03426.ConvexAnalysis
public import Papers.arxiv_2507_03426.Defs
public import Papers.arxiv_2507_03426.LowerSemicontinuity

import Mathlib.Topology.Metrizable.Uniformity

/-!
# Elementary Resistance, Dual Representation, and Lower Semicontinuity on Function Spaces

Formalization of Sections 3.1--3.2 (omitting Example 3.13) of *Nonlinear resistance forms* by
Simon Puchert and Marcel Schmidt (`arXiv:2507.03426v1`), proved under standard Lean axioms.

## Source correspondence
Read against `25_nonlinear_resistance_forms_2.tex`
(lines 957--1234): Remark 3.2, Proposition 3.3, Corollary 3.4, Remark 3.5, Corollary 3.6,
Remark 3.7, Corollary 3.8, Remark 3.9, Theorems 3.10--3.11, and Remark 3.12.

## Formalization notes
The printed claim $R(x, z) \le R_\infty(x) + R_\infty(z)$ in Proposition 3.3(a) fails without
symmetry (`boolAsymForm`, `proposition3_3a_printed_counterexample`,
`not_elementaryResistance_le_add_elementaryResistanceInfty`); the sharp asymmetric repair is
`elementaryResistance_le_add_elementaryResistanceInfty_neg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal Uniformity

variable {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}

/-! ### 1. Boundary-Point Extension -/

/-- The boundary extension `boundaryExtension ℰ` preserves grounded convexity. -/
theorem isGroundedConvex_boundaryExtension (hℰ : Convex.IsGroundedConvex ℰ) :
    Convex.IsGroundedConvex (boundaryExtension ℰ) := by
  refine (Convex.isGroundedConvex_iff _).mpr ⟨by simpa [boundaryExtension_apply,
    show (fun _ : X ↦ (0 : ℝ)) = 0 from rfl] using hℰ.map_zero, fun f g a b ha hb hab ↦ ?_⟩
  simpa only [boundaryExtension_apply, show (fun x ↦ (a • f + b • g) (some x) -
    (a • f + b • g) none) = a • (fun x ↦ f (some x) - f none) + b • (fun x ↦ g (some x) - g none)
    by ext x; simp [smul_eq_mul]; ring] using hℰ.convex_combo ha hb hab

/-- If `ℰ` is even, then `boundaryExtension ℰ` is even. -/
theorem boundaryExtension_even (hsym : ∀ f, ℰ (-f) = ℰ f) (f : Option X → ℝ) :
    boundaryExtension ℰ (-f) = boundaryExtension ℰ f := by
  simp only [boundaryExtension_apply, Pi.neg_apply, show ∀ g : Option X → ℝ,
    (fun x ↦ -g (some x) - -g none) = -(fun x ↦ g (some x) - g none) from
      fun g ↦ by ext x; simp; ring, hsym]

/-- If `ℰ` is lower semicontinuous for pointwise convergence, so is `boundaryExtension ℰ`. -/
theorem lowerSemicontinuous_boundaryExtension (hlsc : LowerSemicontinuous ℰ) :
    LowerSemicontinuous (boundaryExtension ℰ) :=
  (show boundaryExtension ℰ = ℰ ∘ fun (f : Option X → ℝ) x ↦ f (some x) - f none from
    funext (boundaryExtension_apply ℰ)) ▸
    hlsc.comp (continuous_pi fun x ↦ (continuous_apply (some x)).sub (continuous_apply none))

/-- Elementary resistance between `some x` and `none` equals `elementaryResistanceInfty ℰ x`. -/
theorem elementaryResistance_boundaryExtension_some_none (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    elementaryResistance (boundaryExtension ℰ) (some x) none = elementaryResistanceInfty ℰ x := by
  rw [elementaryResistance_apply, elementaryResistanceInfty_apply]
  exact le_antisymm (iSup₂_le fun f hf ↦ le_iSup₂_of_le (fun y ↦ f (some y) - f none)
    (by simpa [boundaryExtension_apply] using hf) le_rfl) (iSup₂_le fun g hg ↦
    le_iSup₂_of_le (Option.elim' 0 g) (by simpa [boundaryExtension_apply] using hg) (by simp))

/-- Elementary resistance between `some x` and `some y` equals `elementaryResistance ℰ x y`. -/
theorem elementaryResistance_boundaryExtension_some_some (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) :
    elementaryResistance (boundaryExtension ℰ) (some x) (some y) =
      elementaryResistance ℰ x y := by
  rw [elementaryResistance_apply, elementaryResistance_apply]
  exact le_antisymm (iSup₂_le fun f hf ↦ le_iSup₂_of_le (fun z ↦ f (some z) - f none)
    (by simpa [boundaryExtension_apply] using hf) (by simp [sub_sub_sub_cancel_right]))
    (iSup₂_le fun g hg ↦ le_iSup₂_of_le (Option.elim' 0 g)
      (by simpa [boundaryExtension_apply] using hg) (by simp))

/-- Effective domain characterization for `boundaryExtension ℰ`. -/
theorem modularDomain_boundaryExtension_iff (ℰ : (X → ℝ) → ℝ≥0∞) (g : X → ℝ) :
    g ∈ Convex.modularDomain ℰ ↔
      ∃ f ∈ Convex.modularDomain (boundaryExtension ℰ), f none = 0 ∧ g = fun x ↦ f (some x) :=
  ⟨fun hg ↦ ⟨Option.elim' 0 g, by simpa [Convex.mem_modularDomain_iff, boundaryExtension_apply]
    using hg, rfl, rfl⟩, fun ⟨f, hf, hf0, hgf⟩ ↦ by
      simpa [hgf, Convex.mem_modularDomain_iff, boundaryExtension_apply, hf0] using hf⟩

/-! ### 2. Basic Inequalities, Erratum Counterexample, and Orlicz Identity -/

/-- Diagonal elementary resistance vanishes: `R(x, x) = 0`. -/
theorem elementaryResistance_self (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    elementaryResistance ℰ x x = 0 := by rw [elementaryResistance_apply]; simp

/-- Triangle inequality for elementary resistance: `R(x, z) ≤ R(x, y) + R(y, z)`. -/
theorem elementaryResistance_triangle (ℰ : (X → ℝ) → ℝ≥0∞) (x y z : X) :
    elementaryResistance ℰ x z ≤ elementaryResistance ℰ x y + elementaryResistance ℰ y z := by
  rw [elementaryResistance_apply, elementaryResistance_apply, elementaryResistance_apply]
  refine iSup₂_le fun f hf ↦ ?_; rw [← sub_add_sub_cancel (f x) (f y) (f z)]
  exact ENNReal.ofReal_add_le.trans (add_le_add (le_iSup₂_of_le f hf le_rfl)
    (le_iSup₂_of_le f hf le_rfl))

/-- Sharp asymmetric triangle bound: `R(ℰ, x, z) ≤ R_∞(ℰ, x) + R_∞(ℰ ∘ Neg.neg, z)`. -/
theorem elementaryResistance_le_add_elementaryResistanceInfty_neg (ℰ : (X → ℝ) → ℝ≥0∞)
    (x z : X) :
    elementaryResistance ℰ x z ≤
      elementaryResistanceInfty ℰ x + elementaryResistanceInfty (fun f ↦ ℰ (-f)) z := by
  simp only [elementaryResistance_apply, elementaryResistanceInfty_apply]
  refine iSup₂_le fun f hf ↦ ?_; rw [sub_eq_add_neg]
  exact ENNReal.ofReal_add_le.trans (add_le_add (le_iSup₂_of_le f hf le_rfl)
    (le_iSup₂_of_le (-f) (by simpa using hf) le_rfl))

/-- For even functionals, `R(x, z) ≤ R_∞(x) + R_∞(z)`. -/
theorem elementaryResistance_le_add_elementaryResistanceInfty (hsym : ∀ f, ℰ (-f) = ℰ f)
    (x z : X) :
    elementaryResistance ℰ x z ≤
      elementaryResistanceInfty ℰ x + elementaryResistanceInfty ℰ z := by
  simpa [hsym] using elementaryResistance_le_add_elementaryResistanceInfty_neg ℰ x z

/-- Explicit asymmetric grounded convex lower semicontinuous functional on `Bool → ℝ`. -/
def boolAsymForm (f : Bool → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((max (f true) 0) ^ 2 + (max (f false) 0) ^ 2)

theorem boolAsymForm_def : boolAsymForm = fun f ↦
    ENNReal.ofReal ((max (f true) 0) ^ 2 + (max (f false) 0) ^ 2) := by rfl

@[simp, grind =]
theorem boolAsymForm_apply (f : Bool → ℝ) :
    boolAsymForm f = ENNReal.ofReal ((max (f true) 0) ^ 2 + (max (f false) 0) ^ 2) := by rfl

/-- Grounded convexity of `boolAsymForm`. -/
theorem isGroundedConvex_boolAsymForm : Convex.IsGroundedConvex boolAsymForm := by
  refine (Convex.isGroundedConvex_iff _).mpr ⟨by simp, fun f g a b ha hb hab ↦ ?_⟩
  have ht (x : Bool) : (max (a * f x + b * g x) 0) ^ 2 ≤
      a * (max (f x) 0) ^ 2 + b * (max (g x) 0) ^ 2 := by
    have hp := pow_le_pow_left₀ (le_max_right (a * f x + b * g x) 0) (max_le (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) hb)) (by positivity)) 2
    have hid : (a * max (f x) 0 + b * max (g x) 0) ^ 2 + a * b * (max (f x) 0 - max (g x) 0) ^ 2 =
        (a + b) * (a * (max (f x) 0) ^ 2 + b * (max (g x) 0) ^ 2) := by ring
    rw [hab, one_mul] at hid
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max (f x) 0 - max (g x) 0))]
  rw [boolAsymForm_apply, boolAsymForm_apply, boolAsymForm_apply, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    change (max (a * f true + b * g true) 0) ^ 2 + (max (a * f false + b * g false) 0) ^ 2 ≤ _
    linarith [ht true, ht false])

/-- Lower semicontinuity (indeed continuity) of `boolAsymForm`. -/
theorem lowerSemicontinuous_boolAsymForm : LowerSemicontinuous boolAsymForm :=
  (ENNReal.continuous_ofReal.comp ((((continuous_apply true).max continuous_const).pow 2).add
    (((continuous_apply false).max continuous_const).pow 2))).lowerSemicontinuous

/-- Every point on `Bool` has `elementaryResistanceInfty boolAsymForm x = 1`. -/
theorem elementaryResistanceInfty_boolAsymForm_eq_one (x : Bool) :
    elementaryResistanceInfty boolAsymForm x = 1 := by
  rw [elementaryResistanceInfty_apply]; refine le_antisymm (iSup₂_le fun f hf ↦ ?_) ?_
  · rw [boolAsymForm_apply, ENNReal.ofReal_le_one] at hf
    have hfx2 : (max (f x) 0) ^ 2 ≤ 1 := by
      cases x <;> nlinarith [sq_nonneg (max (f true) 0), sq_nonneg (max (f false) 0)]
    exact (ENNReal.ofReal_le_ofReal (by nlinarith [le_max_left (f x) 0])).trans_eq
      ENNReal.ofReal_one
  · refine le_trans (by simp) (le_iSup₂_of_le (fun y ↦ if y = x then (1 : ℝ) else 0) ?_ le_rfl)
    cases x <;> simp [boolAsymForm_apply]

/-- Resistance from `true` to `false` under `boolAsymForm` is `⊤`. -/
theorem elementaryResistance_boolAsymForm_true_false_eq_top :
    elementaryResistance boolAsymForm true false = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_; rw [elementaryResistance_apply]
  exact le_trans (by simp) (le_iSup₂_of_le (fun b ↦ if b then (0 : ℝ) else -(r : ℝ))
    (by simp [boolAsymForm_apply]) le_rfl)

/-- Counterexample witness showing `boolAsymForm` satisfies grounded convexity, lower
semicontinuity, and finite `R_∞`, while `R(true, false) ≤ R_∞(true) + R_∞(false)` fails. -/
theorem proposition3_3a_printed_counterexample :
    Convex.IsGroundedConvex boolAsymForm ∧ LowerSemicontinuous boolAsymForm ∧
      (∀ x : Bool, elementaryResistanceInfty boolAsymForm x < ⊤) ∧
      ¬ (elementaryResistance boolAsymForm true false ≤
        elementaryResistanceInfty boolAsymForm true +
          elementaryResistanceInfty boolAsymForm false) :=
  ⟨isGroundedConvex_boolAsymForm, lowerSemicontinuous_boolAsymForm,
    fun x ↦ by rw [elementaryResistanceInfty_boolAsymForm_eq_one]; exact ENNReal.one_lt_top, by
      simp [elementaryResistance_boolAsymForm_true_false_eq_top,
        elementaryResistanceInfty_boolAsymForm_eq_one]⟩

/-- Disproof of the unreflected asymmetric claim `R(x, z) ≤ R_∞(x) + R_∞(z)` under all standing
hypotheses (`[Nonempty X]` and `Convex.IsGroundedConvex ℰ`). -/
theorem not_elementaryResistance_le_add_elementaryResistanceInfty :
    ¬ (∀ {X : Type*} [Nonempty X] (ℰ : (X → ℝ) → ℝ≥0∞), Convex.IsGroundedConvex ℰ →
      ∀ x z : X, elementaryResistance ℰ x z ≤
        elementaryResistanceInfty ℰ x + elementaryResistanceInfty ℰ z) := by
  intro h; let ℰ' : (ULift Bool → ℝ) → ℝ≥0∞ := fun f ↦ boolAsymForm (f ∘ ULift.up)
  have hbd := h ℰ' ((Convex.isGroundedConvex_iff _).mpr ⟨isGroundedConvex_boolAsymForm.map_zero,
    fun _ _ _ _ ↦ isGroundedConvex_boolAsymForm.convex_combo⟩) (ULift.up true) (ULift.up false)
  have hR : elementaryResistance boolAsymForm true false ≤
      elementaryResistance ℰ' (ULift.up true) (ULift.up false) := by
    rw [elementaryResistance_apply, elementaryResistance_apply]
    exact iSup₂_le fun f hf ↦ le_iSup₂_of_le (fun u ↦ f u.down) hf le_rfl
  have hRinf (b : Bool) : elementaryResistanceInfty ℰ' (ULift.up b) ≤
      elementaryResistanceInfty boolAsymForm b := by
    rw [elementaryResistanceInfty_apply, elementaryResistanceInfty_apply]
    exact iSup₂_le fun g hg ↦ le_iSup₂_of_le (g ∘ ULift.up) hg le_rfl
  exact proposition3_3a_printed_counterexample.2.2.2
    (hR.trans (hbd.trans (add_le_add (hRinf true) (hRinf false))))

private lemma ofReal_linear_le_mul_luxemburg (hℰ : Convex.IsGroundedConvex ℰ)
    {L : (X → ℝ) → ℝ} (hsmul : ∀ (c : ℝ) (g : X → ℝ), L (c • g) = c * L g) {R : ℝ≥0∞}
    (hR : R < ⊤) (hbound : ∀ g : X → ℝ, ℰ g ≤ 1 → ENNReal.ofReal (L g) ≤ R)
    {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ) :
    ENNReal.ofReal (L f) ≤ R * Convex.luxemburgFunctional ℰ f := by
  set S : Set ℝ≥0∞ := {r | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ℰ (c⁻¹ • f) ≤ 1}
  have hne : S.Nonempty := by_contra fun h ↦ by
    have hfin := (hℰ.luxemburgFunctional_lt_top_iff f).mpr hf
    simp [Convex.luxemburgFunctional_apply, S, not_nonempty_iff_eq_empty.mp h] at hfin
  have : Nonempty S := hne.to_subtype
  rw [Convex.luxemburgFunctional_apply]; change ENNReal.ofReal (L f) ≤ R * sInf S
  rw [sInf_eq_iInf', ENNReal.mul_iInf fun htop _ ↦ absurd htop hR.ne]
  refine le_iInf fun ⟨_, c, hc, rfl, hcf⟩ ↦ ?_
  rcases le_total (L f) 0 with hle | _
  · simp [ENNReal.ofReal_of_nonpos hle]
  · rw [← mul_inv_cancel_left₀ hc.ne' (L f), ENNReal.ofReal_mul hc.le, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hsmul c⁻¹ f ▸ hbound (c⁻¹ • f) hcf) (by positivity)

private lemma real_le_of_ofReal_le_mul (hℰ : Convex.IsGroundedConvex ℰ)
    {r : ℝ} {R : ℝ≥0∞} (hR : R < ⊤) {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ)
    (h : ENNReal.ofReal r ≤ R * Convex.luxemburgFunctional ℰ f) :
    r ≤ R.toReal * (Convex.luxemburgFunctional ℰ f).toReal := by
  rcases le_total r 0 with hle | _
  · exact hle.trans (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hR.ne,
      ENNReal.ofReal_toReal ((hℰ.luxemburgFunctional_lt_top_iff f).mpr hf).ne]

/-- `ℝ≥0∞`-valued point-difference bound by elementary resistance times the Luxemburg gauge. -/
theorem ofReal_sub_le_elementaryResistance_mul_luxemburg (hℰ : Convex.IsGroundedConvex ℰ)
    {x y : X} (hR : elementaryResistance ℰ x y < ⊤) {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ) :
    ENNReal.ofReal (f x - f y) ≤ elementaryResistance ℰ x y * Convex.luxemburgFunctional ℰ f :=
  ofReal_linear_le_mul_luxemburg hℰ (L := fun g ↦ g x - g y)
    (fun _ _ ↦ by simp [smul_eq_mul]; ring) hR
    (fun g hg ↦ by rw [elementaryResistance_apply]; exact le_iSup₂_of_le g hg le_rfl) hf

/-- Real point-difference bound by elementary resistance times the Luxemburg gauge on `M(ℰ)`. -/
theorem sub_le_elementaryResistance_mul_luxemburg (hℰ : Convex.IsGroundedConvex ℰ)
    {x y : X} (hR : elementaryResistance ℰ x y < ⊤) {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ) :
    f x - f y ≤ (elementaryResistance ℰ x y).toReal * (Convex.luxemburgFunctional ℰ f).toReal :=
  real_le_of_ofReal_le_mul hℰ hR hf (ofReal_sub_le_elementaryResistance_mul_luxemburg hℰ hR hf)

/-- `ℝ≥0∞`-valued pointwise bound by resistance to infinity times the Luxemburg gauge. -/
theorem ofReal_apply_le_elementaryResistanceInfty_mul_luxemburg (hℰ : Convex.IsGroundedConvex ℰ)
    {x : X} (hR : elementaryResistanceInfty ℰ x < ⊤) {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ) :
    ENNReal.ofReal (f x) ≤ elementaryResistanceInfty ℰ x * Convex.luxemburgFunctional ℰ f :=
  ofReal_linear_le_mul_luxemburg hℰ (L := fun g ↦ g x) (fun _ _ ↦ rfl) hR
    (fun g hg ↦ by rw [elementaryResistanceInfty_apply]; exact le_iSup₂_of_le g hg le_rfl) hf

/-- Real pointwise bound by resistance to infinity times the Luxemburg gauge on `M(ℰ)`. -/
theorem apply_le_elementaryResistanceInfty_mul_luxemburg (hℰ : Convex.IsGroundedConvex ℰ)
    {x : X} (hR : elementaryResistanceInfty ℰ x < ⊤) {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ) :
    f x ≤ (elementaryResistanceInfty ℰ x).toReal * (Convex.luxemburgFunctional ℰ f).toReal :=
  real_le_of_ofReal_le_mul hℰ hR hf
    (ofReal_apply_le_elementaryResistanceInfty_mul_luxemburg hℰ hR hf)

/-- Symmetry of elementary resistance when `ℰ` is even: `R(x, y) = R(y, x)`. -/
theorem elementaryResistance_comm (hsym : ∀ f, ℰ (-f) = ℰ f) (x y : X) :
    elementaryResistance ℰ x y = elementaryResistance ℰ y x := by
  have hle (u v : X) : elementaryResistance ℰ u v ≤ elementaryResistance ℰ v u := by
    rw [elementaryResistance_apply, elementaryResistance_apply]
    exact iSup₂_le fun f hf ↦ le_iSup₂_of_le (-f) (by rwa [hsym])
      (by simp [sub_eq_add_neg, add_comm])
  exact le_antisymm (hle x y) (hle y x)

private lemma iSup_abs_eq_iSup_of_symm (hsym : ∀ f, ℰ (-f) = ℰ f)
    (L : (X → ℝ) → ℝ) (hneg : ∀ f, L (-f) = -L f) :
    (⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal |L f|) =
      ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (L f) := by
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_)
    (iSup₂_le fun f hf ↦ le_iSup₂_of_le f hf (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  rcases le_total 0 (L f) with h | h
  · rw [abs_of_nonneg h]; exact le_iSup₂_of_le f hf le_rfl
  · rw [abs_of_nonpos h, ← hneg]; exact le_iSup₂_of_le (-f) (by rwa [hsym]) le_rfl

/-- Absolute-value supremum formula for `elementaryResistance` in the symmetric case. -/
theorem elementaryResistance_eq_iSup_abs (hsym : ∀ f, ℰ (-f) = ℰ f) (x y : X) :
    elementaryResistance ℰ x y = ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal |f x - f y| := by
  rw [elementaryResistance_apply]
  exact (iSup_abs_eq_iSup_of_symm hsym (fun g ↦ g x - g y) fun g ↦ by simp; ring).symm

/-- Absolute-value supremum formula for `elementaryResistanceInfty` in the symmetric case. -/
theorem elementaryResistanceInfty_eq_iSup_abs (hsym : ∀ f, ℰ (-f) = ℰ f) (x : X) :
    elementaryResistanceInfty ℰ x = ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal |f x| := by
  rw [elementaryResistanceInfty_apply]
  exact (iSup_abs_eq_iSup_of_symm hsym (fun g ↦ g x) fun _ ↦ rfl).symm

private lemma abs_linear_le_mul_luxemburg (hsym : ∀ f, ℰ (-f) = ℰ f)
    {L : (X → ℝ) → ℝ} (hnegL : ∀ g, L (-g) = -L g) {C : ℝ} {f : X → ℝ}
    (hf : f ∈ Convex.modularCone ℰ) (hpos : ∀ {g : X → ℝ},
      g ∈ Convex.modularCone ℰ → L g ≤ C * (Convex.luxemburgFunctional ℰ g).toReal) :
    |L f| ≤ C * (Convex.luxemburgFunctional ℰ f).toReal := by
  refine abs_le.mpr ⟨?_, hpos hf⟩
  have hneg := hpos (g := -f)
    (by simpa only [Convex.mem_modularCone_iff_tendsto, smul_neg, hsym] using hf)
  rw [hnegL, Convex.luxemburgFunctional_neg_of_symm hsym] at hneg; linarith

/-- Symmetric absolute-difference bound `|f x - f y| ≤ R(x, y) ‖f‖_L` on `M(ℰ)`. -/
theorem abs_sub_le_elementaryResistance_mul_luxemburg (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) {x y : X} (hR : elementaryResistance ℰ x y < ⊤)
    {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ) :
    |f x - f y| ≤
      (elementaryResistance ℰ x y).toReal * (Convex.luxemburgFunctional ℰ f).toReal :=
  abs_linear_le_mul_luxemburg hsym (L := fun g ↦ g x - g y) (fun g ↦ by simp; ring) hf
    fun hg ↦ sub_le_elementaryResistance_mul_luxemburg hℰ hR hg

/-- Symmetric absolute-value bound `|f x| ≤ R_∞(x) ‖f‖_L` on `M(ℰ)`. -/
theorem abs_apply_le_elementaryResistanceInfty_mul_luxemburg (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) {x : X} (hR : elementaryResistanceInfty ℰ x < ⊤)
    {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ) :
    |f x| ≤ (elementaryResistanceInfty ℰ x).toReal * (Convex.luxemburgFunctional ℰ f).toReal :=
  abs_linear_le_mul_luxemburg hsym (L := fun g ↦ g x) (fun _ ↦ rfl) hf
    fun hg ↦ apply_le_elementaryResistanceInfty_mul_luxemburg hℰ hR hg

/-- For LSC grounded convex `ℰ`, `R(x, y)` equals the dual Orlicz functional at `δ_x - δ_y`. -/
theorem elementaryResistance_eq_orliczFunctional (hℰ : Convex.IsGroundedConvex ℰ)
    (hlsc : LowerSemicontinuous ℰ) (x y : X) :
    elementaryResistance ℰ x y = Convex.orliczFunctional (finsuppPairing X).flip
      (Convex.convexConjugate (finsuppPairing X) ℰ) (diracFinsupp x - diracFinsupp y) := by
  rw [orliczFunctional_convexConjugate_apply (finsuppPairing_surjective X) hℰ hlsc,
    elementaryResistance_apply]; simp only [finsuppPairing_sub_diracFinsupp]; rfl

/-- For LSC grounded convex `ℰ`, `R_∞(x)` equals the dual Orlicz functional at `δ_x`. -/
theorem elementaryResistanceInfty_eq_orliczFunctional (hℰ : Convex.IsGroundedConvex ℰ)
    (hlsc : LowerSemicontinuous ℰ) (x : X) :
    elementaryResistanceInfty ℰ x = Convex.orliczFunctional (finsuppPairing X).flip
      (Convex.convexConjugate (finsuppPairing X) ℰ) (diracFinsupp x) := by
  rw [orliczFunctional_convexConjugate_apply (finsuppPairing_surjective X) hℰ hlsc,
    elementaryResistanceInfty_apply]; simp only [finsuppPairing_diracFinsupp]; rfl

/-! ### 3. Elementary Resistance as Dual Norm and Kernel Trichotomy -/

private lemma ofReal_opNorm_eq_iSup (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hlc : Convex.IsLeftContinuous ℰ) {L : (X → ℝ) → ℝ} {R : ℝ≥0∞}
    (hRdef : R = ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (L f))
    (hRbd : R < ⊤ → ∀ f ∈ Convex.modularCone ℰ,
      |L f| ≤ R.toReal * (Convex.luxemburgFunctional ℰ f).toReal)
    (ℓ : StrongDual ℝ (hℰ.LuxemburgModule hsym))
    (hℓ : ∀ f : hℰ.LuxemburgModule hsym, ℓ f = L (f : X → ℝ)) :
    ENNReal.ofReal ‖ℓ‖ = R := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne R ⊤ with rfl | hne; · exact le_top
    exact (ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound ℓ ENNReal.toReal_nonneg
      fun f ↦ by
        rw [Real.norm_eq_abs, hℓ f, hℰ.norm_luxemburgModule hsym f]
        exact hRbd hne.lt_top _ (hℰ.coe_luxemburgModule_mem hsym f))).trans_eq
      (ENNReal.ofReal_toReal hne)
  · rw [hRdef]; refine iSup₂_le fun f hf ↦ ?_
    have hfl := (hℰ.le_one_iff_luxemburgFunctional_le_one hlc f).mp hf
    let f' := hℰ.toLuxemburgModule hsym ⟨f, (hℰ.mem_modularConeSubmodule hsym).mpr
      ((hℰ.luxemburgFunctional_lt_top_iff f).mp (hfl.trans_lt ENNReal.one_lt_top))⟩
    have hnorm : ‖f'‖ ≤ 1 := by
      rw [hℰ.norm_luxemburgModule hsym f', hℰ.coe_toLuxemburgModule]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hfl).trans_eq ENNReal.toReal_one
    exact ENNReal.ofReal_le_ofReal ((hℓ f').symm.trans_le ((le_abs_self _).trans
      ((ℓ.le_opNorm f').trans (mul_le_of_le_one_right (norm_nonneg ℓ) hnorm))))

private lemma lt_top_iff_exists_strongDual_aux (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hlc : Convex.IsLeftContinuous ℰ) {L : (X → ℝ) → ℝ}
    (hadd : ∀ f g, L (f + g) = L f + L g) (hsmul : ∀ (r : ℝ) (f : X → ℝ), L (r • f) = r * L f)
    {R : ℝ≥0∞} (hRdef : R = ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (L f))
    (hRbd : R < ⊤ → ∀ f ∈ Convex.modularCone ℰ,
      |L f| ≤ R.toReal * (Convex.luxemburgFunctional ℰ f).toReal) :
    R < ⊤ ↔ ∃ ℓ : StrongDual ℝ (hℰ.LuxemburgModule hsym),
      ∀ f : hℰ.LuxemburgModule hsym, ℓ f = L (f : X → ℝ) := by
  refine ⟨fun hR ↦ ⟨LinearMap.mkContinuous
    { toFun := fun f ↦ L (f : X → ℝ)
      map_add' := fun f g ↦ hadd f.1 g.1
      map_smul' := fun r f ↦ hsmul r f.1 } R.toReal fun f ↦ by
      rw [Real.norm_eq_abs, hℰ.norm_luxemburgModule hsym f]
      exact hRbd hR _ (hℰ.coe_luxemburgModule_mem hsym f), fun _ ↦ rfl⟩,
    fun ⟨ℓ, hℓ⟩ ↦ (ofReal_opNorm_eq_iSup hℰ hsym hlc hRdef hRbd ℓ hℓ) ▸ ENNReal.ofReal_lt_top⟩

/-- Dual norm of `f ↦ f x - f y` on the Luxemburg module equals `R(x, y)`. -/
theorem elementaryResistance_eq_ofReal_opNorm (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hlc : Convex.IsLeftContinuous ℰ) {x y : X}
    (ℓ : StrongDual ℝ (hℰ.LuxemburgModule hsym))
    (hℓ : ∀ f : hℰ.LuxemburgModule hsym, ℓ f = (f : X → ℝ) x - (f : X → ℝ) y) :
    ENNReal.ofReal ‖ℓ‖ = elementaryResistance ℰ x y :=
  ofReal_opNorm_eq_iSup hℰ hsym hlc (elementaryResistance_apply ℰ x y)
    (fun hR _ hf ↦ abs_sub_le_elementaryResistance_mul_luxemburg hℰ hsym hR hf) ℓ hℓ

/-- `R(x, y) < ⊤` iff `f ↦ f x - f y` is a continuous linear functional on `LuxemburgModule`. -/
theorem elementaryResistance_lt_top_iff_exists_strongDual (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hlc : Convex.IsLeftContinuous ℰ) (x y : X) :
    elementaryResistance ℰ x y < ⊤ ↔
      ∃ ℓ : StrongDual ℝ (hℰ.LuxemburgModule hsym),
        ∀ f : hℰ.LuxemburgModule hsym, ℓ f = (f : X → ℝ) x - (f : X → ℝ) y :=
  lt_top_iff_exists_strongDual_aux hℰ hsym hlc (L := fun f ↦ f x - f y)
    (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp [smul_eq_mul]; ring)
    (elementaryResistance_apply ℰ x y)
    (fun hR _ hf ↦ abs_sub_le_elementaryResistance_mul_luxemburg hℰ hsym hR hf)

/-- Dual norm of `f ↦ f x` on the Luxemburg module equals `R_∞(x)`. -/
theorem elementaryResistanceInfty_eq_ofReal_opNorm (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hlc : Convex.IsLeftContinuous ℰ) {x : X}
    (ℓ : StrongDual ℝ (hℰ.LuxemburgModule hsym))
    (hℓ : ∀ f : hℰ.LuxemburgModule hsym, ℓ f = (f : X → ℝ) x) :
    ENNReal.ofReal ‖ℓ‖ = elementaryResistanceInfty ℰ x :=
  ofReal_opNorm_eq_iSup hℰ hsym hlc (elementaryResistanceInfty_apply ℰ x)
    (fun hR _ hf ↦ abs_apply_le_elementaryResistanceInfty_mul_luxemburg hℰ hsym hR hf) ℓ hℓ

/-- `R_∞(x) < ⊤` iff `f ↦ f x` is a continuous linear functional on `LuxemburgModule`. -/
theorem elementaryResistanceInfty_lt_top_iff_exists_strongDual (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hlc : Convex.IsLeftContinuous ℰ) (x : X) :
    elementaryResistanceInfty ℰ x < ⊤ ↔
      ∃ ℓ : StrongDual ℝ (hℰ.LuxemburgModule hsym),
        ∀ f : hℰ.LuxemburgModule hsym, ℓ f = (f : X → ℝ) x :=
  lt_top_iff_exists_strongDual_aux hℰ hsym hlc (L := fun f ↦ f x)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (elementaryResistanceInfty_apply ℰ x)
    (fun hR _ hf ↦ abs_apply_le_elementaryResistanceInfty_mul_luxemburg hℰ hsym hR hf)

/-- When `R` is everywhere finite, every `f ∈ M(ℰ)` with `‖f‖_L = 0` is constant. -/
theorem mem_constSubmodule_of_luxemburgFunctional_eq_zero (hℰ : Convex.IsGroundedConvex ℰ)
    (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) {f : X → ℝ} (hf : f ∈ Convex.modularCone ℰ)
    (h0 : Convex.luxemburgFunctional ℰ f = 0) : f ∈ constSubmodule X := by
  by_cases hX : Nonempty X
  · obtain ⟨o⟩ := hX; refine (mem_constSubmodule_iff f).mpr ⟨f o, funext fun x ↦ ?_⟩
    have h1 := sub_le_elementaryResistance_mul_luxemburg hℰ (hR x o) hf
    have h2 := sub_le_elementaryResistance_mul_luxemburg hℰ (hR o x) hf
    rw [h0, ENNReal.toReal_zero, mul_zero] at h1 h2
    exact (sub_nonpos.mp h1).antisymm (sub_nonpos.mp h2)
  · exact (mem_constSubmodule_iff f).mpr ⟨0, funext fun x ↦ (not_nonempty_iff.mp hX).elim x⟩

/-- When `ℰ` is even and `R` is finite everywhere, `ker ‖·‖_L ≤ constSubmodule X`. -/
theorem luxemburgKernelSubmodule_le_constSubmodule (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) :
    luxemburgKernelSubmodule hℰ hsym ≤ constSubmodule X := fun _ hf ↦
  mem_constSubmodule_of_luxemburgFunctional_eq_zero hℰ hR
    ((hℰ.mem_modularConeSubmodule hsym).mp (luxemburgKernelSubmodule_le_modularCone hℰ hsym hf))
    ((mem_luxemburgKernelSubmodule_iff hℰ hsym _).mp hf)

/-- When `ℰ` is even and `R` is finite everywhere, `ker ‖·‖_L` is `⊥` or `constSubmodule X`. -/
theorem luxemburgKernelSubmodule_eq_bot_or_eq_constSubmodule (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) :
    luxemburgKernelSubmodule hℰ hsym = ⊥ ∨
      luxemburgKernelSubmodule hℰ hsym = constSubmodule X := by
  by_cases h1 : Function.const X (1 : ℝ) ∈ luxemburgKernelSubmodule hℰ hsym
  · refine Or.inr (le_antisymm (luxemburgKernelSubmodule_le_constSubmodule hℰ hsym hR) ?_)
    rintro f hf; obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff f).mp hf
    exact (show c • Function.const X (1 : ℝ) = Function.const X c by ext; simp) ▸
      (luxemburgKernelSubmodule hℰ hsym).smul_mem c h1
  · refine Or.inl ((Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_)
    obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff f).mp
      (luxemburgKernelSubmodule_le_constSubmodule hℰ hsym hR hf)
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact absurd ((show c⁻¹ • Function.const X c = Function.const X (1 : ℝ) by
        ext; simp [inv_mul_cancel₀ hc]) ▸ (luxemburgKernelSubmodule hℰ hsym).smul_mem c⁻¹ hf) h1

/-! ### 4. Pointed Norm and Metrizability of the Form Topology -/

/-- Pointed seminorm `f ↦ ‖f‖_L + |f o|` on `FormDomainModule hℰ hsym` for a basepoint `o : X`. -/
def pointedFormSeminorm (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f) (o : X) :
    Seminorm ℝ (FormDomainModule hℰ hsym) :=
  Seminorm.of (fun f ↦ ‖formDomainToLuxemburgCLM hℰ hsym f‖ + |(f : X → ℝ) o|)
    (fun f g ↦ (add_le_add (by rw [map_add]; exact norm_add_le _ _) (by
      rw [← formDomainToAmbientCLM_apply, map_add, Pi.add_apply, formDomainToAmbientCLM_apply,
        formDomainToAmbientCLM_apply]; exact abs_add_le _ _)).trans_eq (add_add_add_comm _ _ _ _))
    (fun a f ↦ by
      rw [map_smul, norm_smul, ← formDomainToAmbientCLM_apply, map_smul, Pi.smul_apply,
        smul_eq_mul, formDomainToAmbientCLM_apply, abs_mul, Real.norm_eq_abs]; ring)

@[simp, grind =]
theorem pointedFormSeminorm_apply (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (o : X) (f : FormDomainModule hℰ hsym) : pointedFormSeminorm hℰ hsym o f =
      ‖formDomainToLuxemburgCLM hℰ hsym f‖ + |(f : X → ℝ) o| := by rfl

/-- When `R` is everywhere finite, `pointedFormSeminorm hℰ hsym o` is positive definite. -/
theorem pointedFormSeminorm_eq_zero_iff (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) (o : X)
    (f : FormDomainModule hℰ hsym) : pointedFormSeminorm hℰ hsym o f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0, map_zero]⟩
  rw [pointedFormSeminorm_apply, add_eq_zero_iff_of_nonneg (norm_nonneg _) (abs_nonneg _),
    norm_formDomainToLuxemburgCLM, abs_eq_zero] at h0
  have hfin := (hℰ.luxemburgFunctional_lt_top_iff _).mpr (coe_formDomainModule_mem hℰ hsym f)
  obtain ⟨c, hc⟩ := (mem_constSubmodule_iff _).mp
    (mem_constSubmodule_of_luxemburgFunctional_eq_zero hℰ hR (coe_formDomainModule_mem hℰ hsym f)
      (((ENNReal.toReal_eq_zero_iff _).mp h0.1).resolve_right hfin.ne))
  exact FormDomainModule.ext (Subtype.ext (by rw [hc, (by simpa [hc] using h0.2 : c = 0)]; rfl))

private lemma pointedFormSeminorm_le_mul (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) {a b : X} (hR : elementaryResistance ℰ a b < ⊤)
    (f : FormDomainModule hℰ hsym) :
    pointedFormSeminorm hℰ hsym a f ≤
      (1 + (elementaryResistance ℰ a b).toReal) * pointedFormSeminorm hℰ hsym b f := by
  have hsub := abs_sub_le_elementaryResistance_mul_luxemburg hℰ hsym hR
    (coe_formDomainModule_mem hℰ hsym f)
  rw [← norm_formDomainToLuxemburgCLM] at hsub
  have htri : |(f : X → ℝ) a| ≤ |(f : X → ℝ) a - (f : X → ℝ) b| + |(f : X → ℝ) b| := by
    simpa [sub_add_cancel] using abs_add_le ((f : X → ℝ) a - (f : X → ℝ) b) ((f : X → ℝ) b)
  rw [pointedFormSeminorm_apply, pointedFormSeminorm_apply]
  nlinarith [norm_nonneg (formDomainToLuxemburgCLM hℰ hsym f), abs_nonneg ((f : X → ℝ) b),
    ENNReal.toReal_nonneg (a := elementaryResistance ℰ a b)]

/-- When `R` is finite everywhere, `pointedFormSeminorm hℰ hsym o` induces the topology. -/
theorem formDomainModule_withSeminorms_pointed (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) (o : X) :
    WithSeminorms (fun _ : Unit ↦ pointedFormSeminorm hℰ hsym o) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_unique]
  let p := pointedFormSeminorm hℰ hsym o
  have hp_cont : Continuous p :=
    (show (p : FormDomainModule hℰ hsym → ℝ) = fun f ↦ ‖formDomainToLuxemburgCLM hℰ hsym f‖ +
        |formDomainToAmbientCLM hℰ hsym f o| from funext fun _ ↦ by simp [p]) ▸
      (continuous_norm.comp (formDomainToLuxemburgCLM hℰ hsym).continuous).add
        (continuous_abs.comp ((continuous_apply o).comp
          (formDomainToAmbientCLM hℰ hsym).continuous))
  refine le_antisymm (by rw [← tendsto_iff_comap]; simpa [p, map_zero] using hp_cont.tendsto 0) ?_
  rw [← tendsto_id', tendsto_formDomainModule_iff]
  refine ⟨tendsto_pi_nhds.mpr fun x ↦ squeeze_zero_norm (a := fun f ↦
      (1 + (elementaryResistance ℰ x o).toReal) * p f) (fun f ↦ ?_) ?_, ?_⟩
  · dsimp only [id_eq]; rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (norm_nonneg (formDomainToLuxemburgCLM hℰ hsym f))).trans
      (pointedFormSeminorm_le_mul hℰ hsym (hR x o) f)
  · simpa using (tendsto_const_nhds (x := 1 + (elementaryResistance ℰ x o).toReal)).mul
      (tendsto_comap (f := p) (x := 𝓝 (0 : ℝ)))
  · rw [map_zero]; exact squeeze_zero_norm (a := p) (fun f ↦ by
      rw [pointedFormSeminorm_apply]; exact le_add_of_nonneg_right (abs_nonneg _)) tendsto_comap

/-- When `R` is everywhere finite, `FormDomainModule hℰ hsym` is first-countable. -/
theorem firstCountableTopology_formDomainModule_of_elementaryResistance_lt_top
    (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) :
    FirstCountableTopology (FormDomainModule hℰ hsym) := by
  by_cases hX : Nonempty X
  · exact (formDomainModule_withSeminorms_pointed hℰ hsym hR hX.some).firstCountableTopology
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have : Subsingleton (FormDomainModule hℰ hsym) :=
      ⟨fun _ _ ↦ FormDomainModule.ext (Subtype.ext (Subsingleton.elim _ _))⟩
    infer_instance

/-- When `R` is everywhere finite, `FormDomainModule hℰ hsym` is metrizable. -/
theorem metrizableSpace_formDomainModule_of_elementaryResistance_lt_top
    (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) :
    TopologicalSpace.MetrizableSpace (FormDomainModule hℰ hsym) := by
  have := firstCountableTopology_formDomainModule_of_elementaryResistance_lt_top hℰ hsym hR
  have : (𝓤 (FormDomainModule hℰ hsym)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.metrizableSpace

/-- Equivalence of `pointedFormSeminorm hℰ hsym o` and `pointedFormSeminorm hℰ hsym o'`. -/
theorem pointedFormSeminorm_equiv (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) (o o' : X) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ f, pointedFormSeminorm hℰ hsym o f ≤ C₁ * pointedFormSeminorm hℰ hsym o' f) ∧
      (∀ f, pointedFormSeminorm hℰ hsym o' f ≤ C₂ * pointedFormSeminorm hℰ hsym o f) :=
  ⟨1 + (elementaryResistance ℰ o o').toReal, 1 + (elementaryResistance ℰ o' o).toReal,
    by positivity, by positivity,
    pointedFormSeminorm_le_mul hℰ hsym (hR o o'), pointedFormSeminorm_le_mul hℰ hsym (hR o' o)⟩

/-! ### 5. Characterizations of Lower Semicontinuity for Constant and Trivial Kernels -/

/-- The constant-function subspace `constSubmodule X` is closed in `X → ℝ`. -/
theorem isClosed_constSubmodule (X : Type*) : IsClosed (constSubmodule X : Set (X → ℝ)) := by
  have heq : (constSubmodule X : Set (X → ℝ)) = ⋂ (x : X) (y : X), {f : X → ℝ | f x = f y} := by
    ext f; simp only [SetLike.mem_coe, mem_constSubmodule_iff, mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨c, hc⟩ x y ↦ by simp [hc], fun h ↦ ?_⟩
    by_cases hX : Nonempty X
    · exact ⟨f hX.some, funext fun x ↦ h x hX.some⟩
    · exact ⟨0, funext fun x ↦ (not_nonempty_iff.mp hX).elim x⟩
  exact heq ▸ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_eq (continuous_apply x) (continuous_apply y)

private lemma continuous_luxemburgQuotientToAmbient_of_bound (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hbd : ∀ (S : Finset X), ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : hℰ.modularConeSubmodule hsym, ∃ g : X → ℝ,
        g - f.1 ∈ luxemburgKernelSubmodule hℰ hsym ∧
        ∀ x ∈ S, |g x| ≤ C * (Convex.luxemburgFunctional ℰ f.1).toReal) :
    Continuous (luxemburgQuotientToAmbient hℰ hsym) := by
  refine continuous_of_continuousAt_zero _ ?_; rw [ContinuousAt, map_zero]; intro Uq hUq
  let K := luxemburgKernelSubmodule hℰ hsym
  have hU : K.mkQ ⁻¹' Uq ∈ 𝓝 (0 : X → ℝ) :=
    (Submodule.continuous_mkQ K).continuousAt.preimage_mem_nhds (by simpa using hUq)
  rw [nhds_pi, Filter.mem_pi] at hU; obtain ⟨S, hS, U, hU_nhds, hSU⟩ := hU
  lift S to Finset X using hS; change ∀ x, U x ∈ 𝓝 (0 : ℝ) at hU_nhds
  obtain ⟨ε, hε0, hεU⟩ :=
    Metric.mem_nhds_iff.mp ((Filter.biInter_finset_mem S).mpr fun x _ ↦ hU_nhds x)
  obtain ⟨C, hC0, hSg⟩ := hbd S
  refine Metric.mem_nhds_iff.mpr ⟨ε / (1 + C), div_pos hε0 (by positivity), fun q hq ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hq
  obtain ⟨f, rfl⟩ := surjective_mkLuxemburgQuotient hℰ hsym q
  rw [norm_mkLuxemburgQuotient] at hq; obtain ⟨g, hgf, hgx⟩ := hSg f
  change luxemburgQuotientToAmbient hℰ hsym (mkLuxemburgQuotient hℰ hsym f) ∈ Uq
  rw [luxemburgQuotientToAmbient_mk, ((Submodule.Quotient.eq K).mpr hgf).symm]
  refine hSU fun x hx ↦ Set.mem_iInter₂.mp (hεU (Metric.mem_ball.mpr ?_)) x hx
  rw [dist_zero_right, Real.norm_eq_abs]
  exact (hgx x hx).trans_lt ((mul_le_mul_of_nonneg_right (by linarith)
    ENNReal.toReal_nonneg).trans_lt ((mul_lt_mul_of_pos_left hq (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity))))

/-- Continuity of `luxemburgQuotientToAmbient` when `ker ‖·‖_L = constSubmodule X` and `R < ⊤`. -/
theorem continuous_luxemburgQuotientToAmbient_of_const_kernel (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hker : luxemburgKernelSubmodule hℰ hsym = constSubmodule X)
    (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) :
    Continuous (luxemburgQuotientToAmbient hℰ hsym) :=
  continuous_luxemburgQuotientToAmbient_of_bound hℰ hsym fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | ⟨o, _⟩
    · exact ⟨0, le_rfl, fun f ↦ ⟨f.1, by simp, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩⟩
    · refine ⟨∑ x ∈ S, (elementaryResistance ℰ x o).toReal,
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, fun f ↦
          ⟨f.1 - Function.const X (f.1 o), by
            rw [sub_sub_cancel_left, neg_mem_iff, hker, mem_constSubmodule_iff]
            exact ⟨f.1 o, rfl⟩,
          fun x hx ↦ (abs_sub_le_elementaryResistance_mul_luxemburg hℰ hsym (hR x o)
            ((hℰ.mem_modularConeSubmodule hsym).mp f.2)).trans (mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun y ↦ (elementaryResistance ℰ y o).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) hx) ENNReal.toReal_nonneg)⟩⟩

/-- Non-reflexive implication for constant kernel: `LowerSemicontinuous ℰ` implies completeness
of `LuxemburgQuotient hℰ hsym` and radial left-continuity of `ℰ`. -/
theorem lowerSemicontinuous_const_kernel_imp (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hker : luxemburgKernelSubmodule hℰ hsym = constSubmodule X)
    (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) (hlsc : LowerSemicontinuous ℰ) :
    CompleteSpace (LuxemburgQuotient hℰ hsym) ∧ Convex.IsLeftContinuous ℰ := by
  have := firstCountableTopology_formDomainModule_of_elementaryResistance_lt_top hℰ hsym hR
  exact completeSpace_luxemburgQuotient_of_lsc_of_continuous hℰ hsym hlsc
    (continuous_luxemburgQuotientToAmbient_of_const_kernel hℰ hsym hker hR)

/-- Characterization of lower semicontinuity for reflexive `ℰ` with constant kernel. -/
theorem lowerSemicontinuous_iff_completeSpace_of_const_kernel (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hrefl : IsReflexiveModular hℰ hsym)
    (hker : luxemburgKernelSubmodule hℰ hsym = constSubmodule X)
    (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) :
    LowerSemicontinuous ℰ ↔
      CompleteSpace (LuxemburgQuotient hℰ hsym) ∧ Convex.IsLeftContinuous ℰ := by
  refine ⟨lowerSemicontinuous_const_kernel_imp hℰ hsym hker hR, fun ⟨hcomp, hlc⟩ ↦ ?_⟩
  have := firstCountableTopology_formDomainModule_of_elementaryResistance_lt_top hℰ hsym hR
  exact (two_imply_third hℰ hsym hrefl).2.2 ⟨hker ▸ isClosed_constSubmodule X,
    continuous_luxemburgQuotientToAmbient_of_const_kernel hℰ hsym hker hR⟩ ⟨hcomp, hlc⟩

/-- Equivalence of sequential and full lower semicontinuity under finite elementary resistance. -/
theorem seqLowerSemicontinuous_iff_lowerSemicontinuous_of_const_kernel
    (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hrefl : IsReflexiveModular hℰ hsym) (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) :
    SeqLowerSemicontinuous ℰ ↔ LowerSemicontinuous ℰ := by
  have := firstCountableTopology_formDomainModule_of_elementaryResistance_lt_top hℰ hsym hR
  exact (lowerSemicontinuous_iff_seqLowerSemicontinuous_of_firstCountable hℰ hsym hrefl).symm

private lemma continuous_luxemburgQuotientToAmbient_of_elementaryResistanceInfty_lt_top
    (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hRinf : ∀ x, elementaryResistanceInfty ℰ x < ⊤) :
    Continuous (luxemburgQuotientToAmbient hℰ hsym) :=
  continuous_luxemburgQuotientToAmbient_of_bound hℰ hsym fun S ↦
    ⟨∑ x ∈ S, (elementaryResistanceInfty ℰ x).toReal,
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, fun f ↦ ⟨f.1, by simp, fun x hx ↦
        (abs_apply_le_elementaryResistanceInfty_mul_luxemburg hℰ hsym (hRinf x)
          ((hℰ.mem_modularConeSubmodule hsym).mp f.2)).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun y ↦ (elementaryResistanceInfty ℰ y).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) hx) ENNReal.toReal_nonneg)⟩⟩

private lemma completeSpace_luxemburgModule_iff_quotient (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hker : luxemburgKernelSubmodule hℰ hsym = ⊥) :
    CompleteSpace (hℰ.LuxemburgModule hsym) ↔ CompleteSpace (LuxemburgQuotient hℰ hsym) :=
  (LinearIsometryEquiv.mk (LinearEquiv.ofBijective
      ((mkLuxemburgQuotient hℰ hsym).comp (hℰ.toLuxemburgModule hsym).symm.toLinearMap)
      ⟨fun f g hfg ↦ by
          let d := (hℰ.toLuxemburgModule hsym).symm (f - g)
          have hs := (mkLuxemburgQuotient_eq_zero_iff hℰ hsym d).mp
            (by simpa [d, map_sub, sub_eq_zero] using hfg)
          have hm : d.1 ∈ (⊥ : Submodule ℝ (X → ℝ)) :=
            hker ▸ (mem_luxemburgKernelSubmodule_iff hℰ hsym d.1).mpr hs
          exact sub_eq_zero.mp
            ((hℰ.toLuxemburgModule hsym).symm.map_eq_zero_iff.mp (Subtype.ext hm)),
        (surjective_mkLuxemburgQuotient hℰ hsym).comp
          (hℰ.toLuxemburgModule hsym).symm.surjective⟩)
      fun f ↦ by
        change ‖mkLuxemburgQuotient hℰ hsym ((hℰ.toLuxemburgModule hsym).symm f)‖ = ‖f‖
        rw [norm_mkLuxemburgQuotient, hℰ.norm_luxemburgModule hsym f,
          ← hℰ.coe_toLuxemburgModule hsym ((hℰ.toLuxemburgModule hsym).symm f),
          LinearEquiv.apply_symm_apply]).toIsometryEquiv.completeSpace_iff

/-- When `∀ x, R_∞(x) < ⊤`, the Luxemburg module is `T0Space`. -/
theorem t0Space_luxemburgModule_of_elementaryResistanceInfty_lt_top
    (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hRinf : ∀ x, elementaryResistanceInfty ℰ x < ⊤) :
    T0Space (hℰ.LuxemburgModule hsym) := by
  refine ⟨fun f g hfg ↦ ?_⟩
  have hnorm : ‖f - g‖ = 0 := (dist_eq_norm f g) ▸ Metric.inseparable_iff.mp hfg
  rw [hℰ.norm_luxemburgModule hsym] at hnorm
  have hfin := (hℰ.luxemburgFunctional_lt_top_iff _).mpr (hℰ.coe_luxemburgModule_mem hsym (f - g))
  have hlux0 := ((ENNReal.toReal_eq_zero_iff _).mp hnorm).resolve_right hfin.ne
  exact sub_eq_zero.mp (Subtype.ext (funext fun x ↦ abs_nonpos_iff.mp (by
    simpa [hlux0] using abs_apply_le_elementaryResistanceInfty_mul_luxemburg hℰ hsym (hRinf x)
      (hℰ.coe_luxemburgModule_mem hsym (f - g)))))

/-- Non-reflexive implication for trivial kernel: lower semicontinuity, `ker ‖·‖_L = ⊥`, and
`R < ⊤` imply radial left-continuity, completeness of `hℰ.LuxemburgModule hsym`, and `R_∞ < ⊤`. -/
theorem trivial_kernel_lsc_imp (hℰ : Convex.IsGroundedConvex ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hlsc : LowerSemicontinuous ℰ) (hker : luxemburgKernelSubmodule hℰ hsym = ⊥)
    (hR : ∀ x y, elementaryResistance ℰ x y < ⊤) :
    Convex.IsLeftContinuous ℰ ∧ CompleteSpace (hℰ.LuxemburgModule hsym) ∧
      (∀ x, elementaryResistanceInfty ℰ x < ⊤) := by
  have hRinf : ∀ x, elementaryResistanceInfty ℰ x < ⊤ := fun x ↦ by
    by_contra! htop
    have hex (n : ℕ) : ∃ g : X → ℝ, ℰ g ≤ 1 ∧ (n : ℝ) + 1 < g x := by
      have hlt : ENNReal.ofReal ((n : ℝ) + 1) < elementaryResistanceInfty ℰ x :=
        (top_le_iff.mp htop) ▸ ENNReal.ofReal_lt_top
      rw [elementaryResistanceInfty_apply, lt_iSup_iff] at hlt
      obtain ⟨g, hg⟩ := hlt; obtain ⟨hg1, hgx⟩ := lt_iSup_iff.mp hg
      exact ⟨g, hg1, not_le.mp fun hle ↦ not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hgx⟩
    choose g hg1 hgx using hex
    let f : ℕ → X → ℝ := fun n ↦ (g n x)⁻¹ • g n
    have hg_pos (n : ℕ) : 0 < g n x := by linarith [hgx n, Nat.cast_nonneg (α := ℝ) n]
    have hfl (n : ℕ) :
        Convex.luxemburgFunctional ℰ (f n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [hℰ.luxemburgFunctional_smul_of_symm hsym, abs_of_pos (inv_pos.mpr (hg_pos n)), one_div]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (hgx n).le))
        ((Convex.luxemburgFunctional_le_ofReal (x := g n) zero_lt_one
          (by simpa using hg1 n)).trans_eq ENNReal.ofReal_one)).trans_eq (mul_one _)
    have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hftend : Tendsto f atTop (𝓝 (Function.const X (1 : ℝ))) := tendsto_pi_nhds.mpr fun y ↦
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
        (g := fun n : ℕ ↦ (elementaryResistance ℰ y x).toReal * (1 / ((n : ℝ) + 1)))
        (fun _ ↦ norm_nonneg _) (fun n ↦ by
          have hsub := abs_sub_le_elementaryResistance_mul_luxemburg hℰ hsym (hR y x)
            ((hℰ.luxemburgFunctional_lt_top_iff _).mp ((hfl n).trans_lt ENNReal.ofReal_lt_top))
          rw [show f n x = 1 from by simp [f, (hg_pos n).ne']] at hsub
          exact (Real.norm_eq_abs _).trans_le (hsub.trans (mul_le_mul_of_nonneg_left
            ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfl n)).trans_eq
              (ENNReal.toReal_ofReal (by positivity))) ENNReal.toReal_nonneg)))
        (by simpa using tendsto_const_nhds.mul ht0))
    have hlim := (LowerSemicontinuous.le_liminf_of_tendsto
      (lowerSemicontinuous_luxemburgFunctional_of_lowerSemicontinuous hℰ hlsc) hftend).trans
      ((Filter.liminf_le_liminf (Eventually.of_forall hfl)).trans_eq
        (by simpa [Function.comp_def] using
          ((ENNReal.continuous_ofReal.tendsto 0).comp ht0).liminf_eq))
    have hm : Function.const X (1 : ℝ) ∈ (⊥ : Submodule ℝ (X → ℝ)) :=
      hker ▸ (mem_luxemburgKernelSubmodule_iff hℰ hsym _).mpr (le_zero_iff.mp hlim)
    exact one_ne_zero (congr_fun hm x)
  have := firstCountableTopology_formDomainModule_of_elementaryResistance_lt_top hℰ hsym hR
  exact ⟨hℰ.isLeftContinuous_of_lowerSemicontinuous hlsc,
    (completeSpace_luxemburgModule_iff_quotient hℰ hsym hker).mpr
      (completeSpace_luxemburgQuotient_of_lsc_of_continuous hℰ hsym hlsc
        (continuous_luxemburgQuotientToAmbient_of_elementaryResistanceInfty_lt_top
          hℰ hsym hRinf)).1, hRinf⟩

/-- Characterization of lower semicontinuity with trivial Luxemburg kernel for reflexive `ℰ`. -/
theorem lowerSemicontinuous_and_trivial_kernel_iff (hℰ : Convex.IsGroundedConvex ℰ)
    (hsym : ∀ f, ℰ (-f) = ℰ f) (hrefl : IsReflexiveModular hℰ hsym) :
    (LowerSemicontinuous ℰ ∧ luxemburgKernelSubmodule hℰ hsym = ⊥ ∧
        ∀ x y, elementaryResistance ℰ x y < ⊤) ↔
      (Convex.IsLeftContinuous ℰ ∧ CompleteSpace (hℰ.LuxemburgModule hsym) ∧
        ∀ x, elementaryResistanceInfty ℰ x < ⊤) := by
  refine ⟨fun ⟨hlsc, hker, hR⟩ ↦ trivial_kernel_lsc_imp hℰ hsym hlsc hker hR,
    fun ⟨hlc, hcomp, hRinf⟩ ↦ ?_⟩
  have hker : luxemburgKernelSubmodule hℰ hsym = ⊥ := (Submodule.eq_bot_iff _).mpr fun f hf ↦ by
    ext x
    have hbd := abs_apply_le_elementaryResistanceInfty_mul_luxemburg hℰ hsym (hRinf x)
      ((hℰ.mem_modularConeSubmodule hsym).mp (luxemburgKernelSubmodule_le_modularCone hℰ hsym hf))
    rw [(mem_luxemburgKernelSubmodule_iff hℰ hsym f).mp hf, ENNReal.toReal_zero, mul_zero] at hbd
    exact abs_nonpos_iff.mp hbd
  have hR : ∀ x y, elementaryResistance ℰ x y < ⊤ := fun x y ↦
    (elementaryResistance_le_add_elementaryResistanceInfty hsym x y).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hRinf x, hRinf y⟩)
  have := firstCountableTopology_formDomainModule_of_elementaryResistance_lt_top hℰ hsym hR
  refine ⟨(two_imply_third hℰ hsym hrefl).2.2 ⟨hker ▸ isClosed_singleton,
    continuous_luxemburgQuotientToAmbient_of_elementaryResistanceInfty_lt_top hℰ hsym hRinf⟩
    ⟨(completeSpace_luxemburgModule_iff_quotient hℰ hsym hker).mp hcomp, hlc⟩, hker, hR⟩

end Papers.arxiv_2507_03426
