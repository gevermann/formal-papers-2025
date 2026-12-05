module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Formánková Levá, Gabriela Holubová,
   "Notes on number of one-troughed travelling waves in asymmetrically supported bending beam",
   arXiv:2501.07940, https://arxiv.org/abs/2501.07940v1, DOI:
   https://doi.org/10.21136/AM.2025.0035-25. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Initial Slope `thetaMin` and Tail Positivity

This module formalizes the existence, uniqueness, bounds, trigonometric identities, and tail
characterization for the minimal admissible interface slope `thetaMin c` of decaying even
one-troughed travelling wave solutions to the fourth-order beam equation on `(-∞, t₁]`.

## Main declarations

- `tStarEq`, `tStarExpr`: transcendental threshold system for `(θ, t*)`.
- `existsUnique_thetaMin`, `thetaMin`, `tStar`: unique negative solution `thetaMin c` and
  associated transition time `tStar c`.
- `thetaMin_neg`, `thetaMin_lt_neg_sqrt`, `thetaMin_spec`, `tStar_mem_Ioo`,
  `thetaMin_first_eq`, `thetaMin_second_eq`, `thetaMin_eq_of_eq`: structural properties of
  `thetaMin c` and `tStar c`.
- `tailProfile`, `tailProfile_le_one_at_thetaMin`, `tailProfile_lt_one_iff`: exact equivalence
  between strict tail positivity (`z₁(t) > -1` for `t < t₁`) and `thetaMin c < θ`.
- `phiStar`, `phiStar_mem_Ioo`, `phiStar_exp_mul_sin`, `neg_thetaMin_eq_div_tan_add`: angle
  reformulation used in the upper bound for the counting function.

## Source correspondence

Corresponds to Section 2 (the derivation of `\theta_{\min}(c)`, `t^{\ast}`, and admissibility
condition `\theta > \theta_{\min}(c)` for the decaying tail `z_1`) in Hana Formánková Levá and
Gabriela Holubová, "Notes on number of one-troughed travelling waves in asymmetrically supported
bending beam", `arXiv:2501.07940`.
-/

public section

namespace Papers.arxiv_2501_07940

/-! ### Private characteristic parameters and algebraic helpers -/

private noncomputable def lam' (c : ℝ) : ℝ :=
  Real.sqrt (2 - c ^ 2) / 2

private noncomputable def om' (c : ℝ) : ℝ :=
  Real.sqrt (2 + c ^ 2) / 2

private lemma lam'_pos {c : ℝ} (hc2 : c ^ 2 < 2) : 0 < lam' c := by
  unfold lam'
  have h : 0 < 2 - c ^ 2 := by linarith
  exact div_pos (Real.sqrt_pos.mpr h) two_pos

private lemma om'_pos (c : ℝ) : 0 < om' c := by
  unfold om'
  have h : 0 < 2 + c ^ 2 := by positivity
  exact div_pos (Real.sqrt_pos.mpr h) two_pos

private lemma lam'_sq_add_om'_sq {c : ℝ} (hc2 : c ^ 2 < 2) : lam' c ^ 2 + om' c ^ 2 = 1 := by
  unfold lam' om'
  have h1 : 0 ≤ 2 - c ^ 2 := by linarith
  have h2 : 0 ≤ 2 + c ^ 2 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  ring

private lemma lam'_div_om' (c : ℝ) :
    lam' c / om' c = Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2) := by
  unfold lam' om'
  rw [div_eq_mul_inv, inv_div, ← mul_div_assoc, div_mul_cancel₀ _ (by norm_num)]

private lemma two_mul_lam' (c : ℝ) : 2 * lam' c = Real.sqrt (2 - c ^ 2) := by
  unfold lam'
  ring

/-! ### Threshold system and unique existence of `thetaMin` -/

/-- The coupled transcendental threshold equations for `(c, θ, t)` characterizing `thetaMin c`
and `tStar c` when `0 < c` and `c ^ 2 < 2`. -/
@[expose] def tStarEq (c θ t : ℝ) : Prop :=
  Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * t) =
    θ ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * θ + 1 ∧
  Real.cos ((Real.sqrt (2 + c ^ 2) / 2) * t) / Real.sin ((Real.sqrt (2 + c ^ 2) / 2) * t) =
    ((Real.sqrt (2 - c ^ 2) / 2) * θ + 1) / ((Real.sqrt (2 + c ^ 2) / 2) * θ)

/-- Definitional unfolding of `tStarEq`. -/
theorem tStarEq_iff (c θ t : ℝ) :
    tStarEq c θ t ↔
      Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * t) =
        θ ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * θ + 1 ∧
      Real.cos ((Real.sqrt (2 + c ^ 2) / 2) * t) / Real.sin ((Real.sqrt (2 + c ^ 2) / 2) * t) =
        ((Real.sqrt (2 - c ^ 2) / 2) * θ + 1) / ((Real.sqrt (2 + c ^ 2) / 2) * θ) :=
  Iff.rfl

/-- Explicit branch formula for `t*` in `(π / ω, 2π / ω)` as a function of `(c, θ)`. -/
@[expose] noncomputable def tStarExpr (c θ : ℝ) : ℝ :=
  (3 * Real.pi / 2 -
    Real.arctan ((Real.sqrt (2 - c ^ 2) / 2 * θ + 1) / (Real.sqrt (2 + c ^ 2) / 2 * θ))) /
    (Real.sqrt (2 + c ^ 2) / 2)

/-- Definitional equation for `tStarExpr`. -/
theorem tStarExpr_def (c θ : ℝ) :
    tStarExpr c θ =
      (3 * Real.pi / 2 -
        Real.arctan ((Real.sqrt (2 - c ^ 2) / 2 * θ + 1) / (Real.sqrt (2 + c ^ 2) / 2 * θ))) /
        (Real.sqrt (2 + c ^ 2) / 2) :=
  rfl

private noncomputable def tStarArg (c θ : ℝ) : ℝ :=
  (lam' c * θ + 1) / (om' c * θ)

private noncomputable def expSide (c θ : ℝ) : ℝ :=
  Real.exp (2 * lam' c * tStarExpr c θ)

private noncomputable def quadSide (c θ : ℝ) : ℝ :=
  θ ^ 2 + 2 * lam' c * θ + 1

private lemma tStarExpr_eq_lam_om (c θ : ℝ) :
    tStarExpr c θ = (3 * Real.pi / 2 - Real.arctan (tStarArg c θ)) / om' c := by
  rfl

private lemma om'_mul_tStarExpr (c θ : ℝ) :
    om' c * tStarExpr c θ = 3 * Real.pi / 2 - Real.arctan (tStarArg c θ) := by
  rw [tStarExpr_eq_lam_om, mul_div_cancel₀ _ (om'_pos c).ne']

private lemma om'_mul_tStarExpr_mem_Ioo (c θ : ℝ) :
    om' c * tStarExpr c θ ∈ Set.Ioo Real.pi (2 * Real.pi) := by
  rw [om'_mul_tStarExpr]
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (tStarArg c θ)
  exact ⟨by linarith, by linarith⟩

private lemma one_lt_expSide {c θ : ℝ} (hc2 : c ^ 2 < 2) : 1 < expSide c θ := by
  unfold expSide
  have hu : Real.pi < om' c * tStarExpr c θ := (om'_mul_tStarExpr_mem_Ioo c θ).1
  have ht : 0 < tStarExpr c θ := by
    nlinarith [om'_pos c, Real.pi_pos]
  have harg : 0 < 2 * lam' c * tStarExpr c θ := mul_pos (mul_pos two_pos (lam'_pos hc2)) ht
  simpa using Real.exp_lt_exp.mpr harg

private lemma expSide_lt_bound {c θ : ℝ} (hc2 : c ^ 2 < 2) :
    expSide c θ < Real.exp (4 * (lam' c / om' c) * Real.pi) := by
  unfold expSide
  have hu : om' c * tStarExpr c θ < 2 * Real.pi := (om'_mul_tStarExpr_mem_Ioo c θ).2
  have hom : 0 < om' c := om'_pos c
  have hlam : 0 < lam' c := lam'_pos hc2
  have ht : tStarExpr c θ < 2 * Real.pi / om' c := (lt_div_iff₀' hom).mpr hu
  have harg : 2 * lam' c * tStarExpr c θ < 4 * (lam' c / om' c) * Real.pi := by
    calc
      2 * lam' c * tStarExpr c θ < 2 * lam' c * (2 * Real.pi / om' c) :=
        mul_lt_mul_of_pos_left ht (by positivity)
      _ = 4 * (lam' c / om' c) * Real.pi := by ring
  exact Real.exp_lt_exp.mpr harg

private lemma tStarArg_strictAntiOn (c : ℝ) : StrictAntiOn (tStarArg c) (Set.Iio 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  change tStarArg c θ₂ < tStarArg c θ₁
  rw [← sub_pos]
  unfold tStarArg
  have hom : 0 < om' c := om'_pos c
  have h1 : θ₁ < 0 := hθ₁
  have h2 : θ₂ < 0 := hθ₂
  have hprod : 0 < om' c * θ₁ * θ₂ := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hom h1) h2
  have hdiff : (lam' c * θ₁ + 1) / (om' c * θ₁) - (lam' c * θ₂ + 1) / (om' c * θ₂) =
      (θ₂ - θ₁) / (om' c * θ₁ * θ₂) := by
    field_simp [hom.ne', h1.ne, h2.ne]
    ring
  rw [hdiff]
  exact div_pos (sub_pos.mpr hlt) hprod

private lemma expSide_strictMonoOn {c : ℝ} (hc2 : c ^ 2 < 2) :
    StrictMonoOn (expSide c) (Set.Iio 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  change expSide c θ₁ < expSide c θ₂
  unfold expSide
  rw [Real.exp_lt_exp]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos two_pos (lam'_pos hc2))
  rw [tStarExpr_eq_lam_om, tStarExpr_eq_lam_om]
  refine div_lt_div_of_pos_right ?_ (om'_pos c)
  have harg : tStarArg c θ₂ < tStarArg c θ₁ := tStarArg_strictAntiOn c hθ₁ hθ₂ hlt
  linarith [Real.arctan_lt_arctan_iff.mpr harg]

private lemma quadSide_eq_sq_add {c θ : ℝ} (hc2 : c ^ 2 < 2) :
    quadSide c θ = (θ + lam' c) ^ 2 + om' c ^ 2 := by
  unfold quadSide
  have hsum : lam' c ^ 2 + om' c ^ 2 = 1 := lam'_sq_add_om'_sq hc2
  linear_combination -hsum

private lemma quadSide_le_one {c θ : ℝ} (hlo : -2 * lam' c ≤ θ) (hhi : θ < 0) :
    quadSide c θ ≤ 1 := by
  unfold quadSide
  nlinarith

private lemma quadSide_strictAntiOn {c : ℝ} : StrictAntiOn (quadSide c) (Set.Iic (-lam' c)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  change quadSide c θ₂ < quadSide c θ₁
  unfold quadSide
  have h1 : θ₁ ≤ -lam' c := hθ₁
  have h2 : θ₂ ≤ -lam' c := hθ₂
  nlinarith

private lemma continuousOn_tStarArg (c : ℝ) {a b : ℝ} (hb : b < 0) :
    ContinuousOn (tStarArg c) (Set.Icc a b) := by
  unfold tStarArg
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro θ hθ
    have hθneg : θ < 0 := lt_of_le_of_lt hθ.2 hb
    exact mul_ne_zero (om'_pos c).ne' hθneg.ne

private lemma continuousOn_expSide_sub_quadSide (c : ℝ) {a b : ℝ} (hb : b < 0) :
    ContinuousOn (fun θ ↦ expSide c θ - quadSide c θ) (Set.Icc a b) := by
  refine ContinuousOn.sub ?_ ?_
  · unfold expSide
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.mul continuousOn_const ?_
    have ht : tStarExpr c =
        fun θ ↦ (3 * Real.pi / 2 - Real.arctan (tStarArg c θ)) / om' c :=
      funext (tStarExpr_eq_lam_om c)
    rw [ht]
    refine ContinuousOn.div ?_ continuousOn_const (fun _ _ ↦ (om'_pos c).ne')
    refine ContinuousOn.sub continuousOn_const ?_
    exact Real.continuous_arctan.comp_continuousOn (continuousOn_tStarArg c hb)
  · unfold quadSide
    fun_prop

/-- For `c ^ 2 < 2`, there exists a unique `θ < 0` satisfying the exponential
equation `exp (2 * λ * tStarExpr c θ) = θ ^ 2 + 2 * λ * θ + 1`. -/
theorem existsUnique_thetaMin {c : ℝ} (hc2 : c ^ 2 < 2) :
    ∃! θ : ℝ, θ < 0 ∧
      Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * tStarExpr c θ) =
        θ ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * θ + 1 := by
  let F : ℝ → ℝ := fun θ ↦ expSide c θ - quadSide c θ
  have hlam : 0 < lam' c := lam'_pos hc2
  have hom : 0 < om' c := om'_pos c
  let b : ℝ := -2 * lam' c
  let a : ℝ := -(Real.exp (2 * (lam' c / om' c) * Real.pi) + 2 * lam' c + 1)
  have hb_neg : b < 0 := by linarith
  have hab : a < b := by
    have hexp : 0 < Real.exp (2 * (lam' c / om' c) * Real.pi) := Real.exp_pos _
    dsimp [a, b]
    linarith
  have hFa : F a < 0 := by
    have h1 : expSide c a < Real.exp (4 * (lam' c / om' c) * Real.pi) := expSide_lt_bound hc2
    have h2 : Real.exp (4 * (lam' c / om' c) * Real.pi) < quadSide c a := by
      rw [quadSide_eq_sq_add hc2]
      have hpos : Real.exp (2 * (lam' c / om' c) * Real.pi) < -(a + lam' c) := by
        dsimp [a]
        linarith
      have hsq : Real.exp (2 * (lam' c / om' c) * Real.pi) ^ 2 < (-(a + lam' c)) ^ 2 :=
        sq_lt_sq' (by linarith [Real.exp_pos (2 * (lam' c / om' c) * Real.pi)]) hpos
      have hexp2 : Real.exp (2 * (lam' c / om' c) * Real.pi) ^ 2 =
          Real.exp (4 * (lam' c / om' c) * Real.pi) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp2, neg_sq] at hsq
      have hom_sq : 0 < om' c ^ 2 := sq_pos_of_pos hom
      linarith
    dsimp [F]
    linarith
  have hFb : 0 < F b := by
    have h1 : 1 < expSide c b := one_lt_expSide hc2
    have h2 : quadSide c b = 1 := by
      unfold quadSide
      dsimp [b]
      ring
    dsimp [F]
    linarith
  have hcont : ContinuousOn F (Set.Icc a b) := continuousOn_expSide_sub_quadSide c hb_neg
  obtain ⟨θ, hθmem, hFθ⟩ := intermediate_value_Icc hab.le hcont ⟨hFa.le, hFb.le⟩
  have hθneg : θ < 0 := lt_of_le_of_lt hθmem.2 hb_neg
  have hF_mono : StrictMonoOn F (Set.Iic b) := by
    intro x hx y hy hxy
    have hx0 : x ∈ Set.Iio 0 := lt_of_le_of_lt hx hb_neg
    have hy0 : y ∈ Set.Iio 0 := lt_of_le_of_lt hy hb_neg
    have hx1 : x ∈ Set.Iic (-lam' c) := le_trans hx (by dsimp [b]; linarith)
    have hy1 : y ∈ Set.Iic (-lam' c) := le_trans hy (by dsimp [b]; linarith)
    have hexp_lt := expSide_strictMonoOn hc2 hx0 hy0 hxy
    have hquad_lt := quadSide_strictAntiOn hx1 hy1 hxy
    dsimp [F]
    linarith
  refine ⟨θ, ⟨hθneg, sub_eq_zero.mp hFθ⟩, ?_⟩
  rintro θ' ⟨hθ'neg, hθ'eq⟩
  have hθ'le : θ' ≤ b := by
    by_contra hnot
    push Not at hnot
    have hq : quadSide c θ' ≤ 1 := quadSide_le_one hnot.le hθ'neg
    have he : 1 < expSide c θ' := one_lt_expSide hc2
    change expSide c θ' = quadSide c θ' at hθ'eq
    linarith
  have hFθ' : F θ' = 0 := sub_eq_zero.mpr hθ'eq
  rcases lt_trichotomy θ' θ with hlt | heq | hgt
  · have := hF_mono hθ'le hθmem.2 hlt
    linarith
  · exact heq
  · have := hF_mono hθmem.2 hθ'le hgt
    linarith

/-- The critical negative interface slope `θ_min(c)` for `0 < c` and `c ^ 2 < 2`, defined as
`0` outside `(0, √2)`. -/
noncomputable def thetaMin (c : ℝ) : ℝ :=
  if h : 0 < c ∧ c ^ 2 < 2 then
    Classical.choose (existsUnique_thetaMin h.2).exists
  else 0

/-- The critical tail duration `t*(c) = tStarExpr c (thetaMin c)`. -/
@[expose] noncomputable def tStar (c : ℝ) : ℝ :=
  tStarExpr c (thetaMin c)

/-- Definitional unfolding of `tStar`. -/
theorem tStar_def (c : ℝ) : tStar c = tStarExpr c (thetaMin c) :=
  rfl

/-- `thetaMin c` is strictly negative for `0 < c` and `c ^ 2 < 2`. -/
theorem thetaMin_neg {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) : thetaMin c < 0 := by
  have h : 0 < c ∧ c ^ 2 < 2 := ⟨hc0, hc2⟩
  rw [thetaMin, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_thetaMin hc2).exists).1

/-- `thetaMin c` satisfies `thetaMin c < -√(2 - c ^ 2)` for `0 < c` and `c ^ 2 < 2`. -/
theorem thetaMin_lt_neg_sqrt {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    thetaMin c < -Real.sqrt (2 - c ^ 2) := by
  have h : 0 < c ∧ c ^ 2 < 2 := ⟨hc0, hc2⟩
  have hspec : Real.exp (2 * lam' c * tStarExpr c (thetaMin c)) =
      thetaMin c ^ 2 + 2 * lam' c * thetaMin c + 1 := by
    rw [thetaMin, dite_eq_left h]
    exact (Classical.choose_spec (existsUnique_thetaMin hc2).exists).2
  have hneg : thetaMin c < 0 := thetaMin_neg hc0 hc2
  by_contra hnot
  push Not at hnot
  rw [← two_mul_lam'] at hnot
  have hle : quadSide c (thetaMin c) ≤ 1 := quadSide_le_one (by linarith) hneg
  have hlt : 1 < expSide c (thetaMin c) := one_lt_expSide hc2
  change expSide c (thetaMin c) = quadSide c (thetaMin c) at hspec
  linarith

/-- Defining exponential identity satisfied by `thetaMin c` and `tStar c`. -/
theorem thetaMin_spec {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * tStar c) =
      thetaMin c ^ 2 + Real.sqrt (2 - c ^ 2) * thetaMin c + 1 := by
  have h : 0 < c ∧ c ^ 2 < 2 := ⟨hc0, hc2⟩
  have hspec : Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * tStarExpr c (thetaMin c)) =
      thetaMin c ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * thetaMin c + 1 := by
    rw [thetaMin, dite_eq_left h]
    exact (Classical.choose_spec (existsUnique_thetaMin hc2).exists).2
  rw [tStar_def]
  calc
    Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * tStarExpr c (thetaMin c))
        = thetaMin c ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * thetaMin c + 1 := hspec
    _ = thetaMin c ^ 2 + Real.sqrt (2 - c ^ 2) * thetaMin c + 1 := by ring

/-- Uniqueness characterization of `thetaMin c` among negative roots of the threshold equation. -/
theorem thetaMin_eq_of_eq {c θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hθ : θ < 0)
    (heq : Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * tStarExpr c θ) =
      θ ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * θ + 1) :
    θ = thetaMin c := by
  have hspec : Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * tStarExpr c (thetaMin c)) =
      thetaMin c ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * thetaMin c + 1 := by
    rw [← tStar_def]
    calc
      Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * tStar c)
          = thetaMin c ^ 2 + Real.sqrt (2 - c ^ 2) * thetaMin c + 1 := thetaMin_spec hc0 hc2
      _ = thetaMin c ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * thetaMin c + 1 := by ring
  exact (existsUnique_thetaMin hc2).unique ⟨hθ, heq⟩ ⟨thetaMin_neg hc0 hc2, hspec⟩

/-- The normalized phase `(√(2 + c ^ 2) / 2) * tStar c` lies in `(π, 2π)`. -/
theorem tStar_mem_Ioo {c : ℝ} :
    (Real.sqrt (2 + c ^ 2) / 2) * tStar c ∈ Set.Ioo Real.pi (2 * Real.pi) :=
  om'_mul_tStarExpr_mem_Ioo c (thetaMin c)

private lemma sin_neg_of_mem_Ioo_pi_two_pi {u : ℝ} (hu : u ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    Real.sin u < 0 := by
  have h1 : 0 < u - Real.pi := by linarith [hu.1]
  have h2 : u - Real.pi < Real.pi := by linarith [hu.2]
  have hsin : Real.sin u = -Real.sin (u - Real.pi) := by
    calc
      Real.sin u = Real.sin (Real.pi + (u - Real.pi)) := by ring_nf
      _ = Real.sin Real.pi * Real.cos (u - Real.pi) +
            Real.cos Real.pi * Real.sin (u - Real.pi) := Real.sin_add _ _
      _ = -Real.sin (u - Real.pi) := by rw [Real.sin_pi, Real.cos_pi]; ring
  rw [hsin]
  exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h1 h2)

/-- `thetaMin c` and `tStar c` satisfy the coupled threshold system `tStarEq`. -/
theorem thetaMin_tStarEq {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    tStarEq c (thetaMin c) (tStar c) := by
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (2 * (Real.sqrt (2 - c ^ 2) / 2) * tStar c)
          = thetaMin c ^ 2 + Real.sqrt (2 - c ^ 2) * thetaMin c + 1 := thetaMin_spec hc0 hc2
      _ = thetaMin c ^ 2 + 2 * (Real.sqrt (2 - c ^ 2) / 2) * thetaMin c + 1 := by ring
  · change Real.cos (om' c * tStar c) / Real.sin (om' c * tStar c) = tStarArg c (thetaMin c)
    rw [tStar_def, om'_mul_tStarExpr]
    set α := Real.arctan (tStarArg c (thetaMin c))
    have hcos : Real.cos (3 * Real.pi / 2 - α) = -Real.sin α := by
      calc
        Real.cos (3 * Real.pi / 2 - α) = Real.cos (Real.pi + (Real.pi / 2 - α)) := by ring_nf
        _ = Real.cos Real.pi * Real.cos (Real.pi / 2 - α) -
              Real.sin Real.pi * Real.sin (Real.pi / 2 - α) := Real.cos_add _ _
        _ = -Real.cos (Real.pi / 2 - α) := by rw [Real.cos_pi, Real.sin_pi]; ring
        _ = -Real.sin α := by rw [Real.cos_pi_div_two_sub]
    have hsin : Real.sin (3 * Real.pi / 2 - α) = -Real.cos α := by
      calc
        Real.sin (3 * Real.pi / 2 - α) = Real.sin (Real.pi + (Real.pi / 2 - α)) := by ring_nf
        _ = Real.sin Real.pi * Real.cos (Real.pi / 2 - α) +
              Real.cos Real.pi * Real.sin (Real.pi / 2 - α) := Real.sin_add _ _
        _ = -Real.sin (Real.pi / 2 - α) := by rw [Real.sin_pi, Real.cos_pi]; ring
        _ = -Real.cos α := by rw [Real.sin_pi_div_two_sub]
    rw [hcos, hsin, neg_div_neg_eq, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

/-- Second matching equation: `exp(λ t*) sin(ω t*) = ω θ_min(c)`. -/
theorem thetaMin_second_eq {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    Real.exp ((Real.sqrt (2 - c ^ 2) / 2) * tStar c) *
        Real.sin ((Real.sqrt (2 + c ^ 2) / 2) * tStar c) =
      (Real.sqrt (2 + c ^ 2) / 2) * thetaMin c := by
  change Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c) = om' c * thetaMin c
  set u := om' c * tStar c
  set θ := thetaMin c
  have hu : u ∈ Set.Ioo Real.pi (2 * Real.pi) := tStar_mem_Ioo
  have hsin_neg : Real.sin u < 0 := sin_neg_of_mem_Ioo_pi_two_pi hu
  have hθ_neg : θ < 0 := thetaMin_neg hc0 hc2
  have hom_pos : 0 < om' c := om'_pos c
  have hcot : Real.cos u / Real.sin u = (lam' c * θ + 1) / (om' c * θ) :=
    (thetaMin_tStarEq hc0 hc2).2
  have hcross : Real.cos u * (om' c * θ) = (lam' c * θ + 1) * Real.sin u := by
    have hne1 : Real.sin u ≠ 0 := hsin_neg.ne
    have hne2 : om' c * θ ≠ 0 := mul_ne_zero hom_pos.ne' hθ_neg.ne
    exact (div_eq_div_iff hne1 hne2).mp hcot
  have hexp_sq : Real.exp (lam' c * tStar c) ^ 2 = (lam' c * θ + 1) ^ 2 + (om' c * θ) ^ 2 := by
    have h2 := thetaMin_spec hc0 hc2
    have hsum : lam' c ^ 2 + om' c ^ 2 = 1 := lam'_sq_add_om'_sq hc2
    have h2' : Real.exp (2 * lam' c * tStar c) = θ ^ 2 + 2 * lam' c * θ + 1 := by
      calc
        Real.exp (2 * lam' c * tStar c) = θ ^ 2 + Real.sqrt (2 - c ^ 2) * θ + 1 := h2
        _ = θ ^ 2 + 2 * lam' c * θ + 1 := by rw [two_mul_lam']
    rw [← Real.exp_nat_mul]
    calc
      Real.exp (↑2 * (lam' c * tStar c)) = Real.exp (2 * lam' c * tStar c) := by
        congr 1; ring
      _ = θ ^ 2 + 2 * lam' c * θ + 1 := h2'
      _ = (lam' c * θ + 1) ^ 2 + (om' c * θ) ^ 2 := by linear_combination -θ ^ 2 * hsum
  have htrig : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hsq : (Real.exp (lam' c * tStar c) * Real.sin u) ^ 2 = (om' c * θ) ^ 2 := by
    calc
      (Real.exp (lam' c * tStar c) * Real.sin u) ^ 2
          = Real.exp (lam' c * tStar c) ^ 2 * Real.sin u ^ 2 := by ring
      _ = ((lam' c * θ + 1) ^ 2 + (om' c * θ) ^ 2) * Real.sin u ^ 2 := by rw [hexp_sq]
      _ = ((lam' c * θ + 1) * Real.sin u) ^ 2 + (om' c * θ) ^ 2 * Real.sin u ^ 2 := by ring
      _ = (Real.cos u * (om' c * θ)) ^ 2 + (om' c * θ) ^ 2 * Real.sin u ^ 2 := by rw [hcross]
      _ = (om' c * θ) ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
      _ = (om' c * θ) ^ 2 := by rw [htrig, mul_one]
  have hlhs_neg : Real.exp (lam' c * tStar c) * Real.sin u < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_neg
  have hrhs_neg : om' c * θ < 0 := mul_neg_of_pos_of_neg hom_pos hθ_neg
  nlinarith

private lemma thetaMin_exp_mul_cos {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    Real.exp (lam' c * tStar c) * Real.cos (om' c * tStar c) = lam' c * thetaMin c + 1 := by
  have hu : om' c * tStar c ∈ Set.Ioo Real.pi (2 * Real.pi) := tStar_mem_Ioo
  have hsin_ne : Real.sin (om' c * tStar c) ≠ 0 := (sin_neg_of_mem_Ioo_pi_two_pi hu).ne
  have hθ_ne : om' c * thetaMin c ≠ 0 := mul_ne_zero (om'_pos c).ne' (thetaMin_neg hc0 hc2).ne
  have hcot : Real.cos (om' c * tStar c) / Real.sin (om' c * tStar c) =
      (lam' c * thetaMin c + 1) / (om' c * thetaMin c) := (thetaMin_tStarEq hc0 hc2).2
  have hcross : Real.cos (om' c * tStar c) * (om' c * thetaMin c) =
      (lam' c * thetaMin c + 1) * Real.sin (om' c * tStar c) :=
    (div_eq_div_iff hsin_ne hθ_ne).mp hcot
  have hsec : Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c) = om' c * thetaMin c :=
    thetaMin_second_eq hc0 hc2
  apply mul_right_cancel₀ hθ_ne
  calc
    (Real.exp (lam' c * tStar c) * Real.cos (om' c * tStar c)) * (om' c * thetaMin c)
        = Real.exp (lam' c * tStar c) *
            (Real.cos (om' c * tStar c) * (om' c * thetaMin c)) := by ring
    _ = Real.exp (lam' c * tStar c) *
            ((lam' c * thetaMin c + 1) * Real.sin (om' c * tStar c)) := by rw [hcross]
    _ = (lam' c * thetaMin c + 1) *
            (Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c)) := by ring
    _ = (lam' c * thetaMin c + 1) * (om' c * thetaMin c) := by rw [hsec]

/-- First matching equation: `exp(λ t*) (λ sin(ω t*) - ω cos(ω t*)) = -ω`. -/
theorem thetaMin_first_eq {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    Real.exp ((Real.sqrt (2 - c ^ 2) / 2) * tStar c) *
        ((Real.sqrt (2 - c ^ 2) / 2) * Real.sin ((Real.sqrt (2 + c ^ 2) / 2) * tStar c) -
          (Real.sqrt (2 + c ^ 2) / 2) * Real.cos ((Real.sqrt (2 + c ^ 2) / 2) * tStar c)) =
      -(Real.sqrt (2 + c ^ 2) / 2) := by
  change Real.exp (lam' c * tStar c) *
      (lam' c * Real.sin (om' c * tStar c) - om' c * Real.cos (om' c * tStar c)) = -om' c
  have h1 := thetaMin_exp_mul_cos hc0 hc2
  have h2 : Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c) = om' c * thetaMin c :=
    thetaMin_second_eq hc0 hc2
  calc
    Real.exp (lam' c * tStar c) *
        (lam' c * Real.sin (om' c * tStar c) - om' c * Real.cos (om' c * tStar c))
        = lam' c * (Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c)) -
            om' c * (Real.exp (lam' c * tStar c) * Real.cos (om' c * tStar c)) := by ring
    _ = lam' c * (om' c * thetaMin c) - om' c * (lam' c * thetaMin c + 1) := by rw [h2, h1]
    _ = -om' c := by ring

/-! ### Exact tail positivity characterization -/

/-- Normalized reflected tail profile `-z₁(t₁ - u / ω)` as a function of `u = -ω s ≥ 0`. -/
@[expose] noncomputable def tailProfile (c θ u : ℝ) : ℝ :=
  Real.exp (-(Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)) * u) *
    (Real.cos u + ((θ + Real.sqrt (2 - c ^ 2) / 2) / (Real.sqrt (2 + c ^ 2) / 2)) * Real.sin u)

/-- Definitional equation for `tailProfile`. -/
theorem tailProfile_def (c θ u : ℝ) :
    tailProfile c θ u =
      Real.exp (-(Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)) * u) *
        (Real.cos u +
          ((θ + Real.sqrt (2 - c ^ 2) / 2) / (Real.sqrt (2 + c ^ 2) / 2)) * Real.sin u) :=
  rfl

private lemma tailProfile_eq_lam_om (c θ u : ℝ) :
    tailProfile c θ u =
      Real.exp (-(lam' c / om' c) * u) * (Real.cos u + ((θ + lam' c) / om' c) * Real.sin u) := by
  rw [tailProfile_def, ← lam'_div_om']
  rfl

private lemma tailProfile_zero (c θ : ℝ) : tailProfile c θ 0 = 1 := by
  simp [tailProfile_def]

private lemma tailProfile_pi (c θ : ℝ) :
    tailProfile c θ Real.pi = -Real.exp (-(lam' c / om' c) * Real.pi) := by
  rw [tailProfile_eq_lam_om, Real.cos_pi, Real.sin_pi]
  ring

private lemma tailProfile_add_two_pi_mul (c θ : ℝ) (k : ℕ) (v : ℝ) :
    tailProfile c θ (2 * Real.pi * k + v) =
      Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) * tailProfile c θ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : 2 * Real.pi * (↑(k + 1) : ℝ) + v = (2 * Real.pi * k + v) + 2 * Real.pi := by
      push_cast; ring
    rw [tailProfile_eq_lam_om, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have ih' : Real.exp (-(lam' c / om' c) * (2 * Real.pi * k + v)) *
        (Real.cos (2 * Real.pi * k + v) + ((θ + lam' c) / om' c) * Real.sin (2 * Real.pi * k + v)) =
        Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) * tailProfile c θ v := by
      rw [← tailProfile_eq_lam_om]
      exact ih
    have hexp : -(lam' c / om' c) * ((2 * Real.pi * k + v) + 2 * Real.pi) =
        -(lam' c / om' c) * (2 * Real.pi * k + v) + -(lam' c / om' c) * (2 * Real.pi) := by ring
    have hexp2 : -(lam' c / om' c) * (2 * Real.pi * (↑(k + 1) : ℝ)) =
        -(lam' c / om' c) * (2 * Real.pi * k) + -(lam' c / om' c) * (2 * Real.pi) := by
      push_cast; ring
    calc
      Real.exp (-(lam' c / om' c) * ((2 * Real.pi * k + v) + 2 * Real.pi)) *
          (Real.cos (2 * Real.pi * k + v) +
            ((θ + lam' c) / om' c) * Real.sin (2 * Real.pi * k + v))
          = Real.exp (-(lam' c / om' c) * (2 * Real.pi)) *
              (Real.exp (-(lam' c / om' c) * (2 * Real.pi * k + v)) *
                (Real.cos (2 * Real.pi * k + v) +
                  ((θ + lam' c) / om' c) * Real.sin (2 * Real.pi * k + v))) := by
            rw [hexp, Real.exp_add]; ring
      _ = Real.exp (-(lam' c / om' c) * (2 * Real.pi)) *
            (Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) * tailProfile c θ v) := by rw [ih']
      _ = Real.exp (-(lam' c / om' c) * (2 * Real.pi * (↑(k + 1) : ℝ))) * tailProfile c θ v := by
            rw [hexp2, Real.exp_add]; ring

private lemma hasDerivAt_tailProfile_aux (r a u : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-r * x) * (Real.cos x + a * Real.sin x))
      (Real.exp (-r * u) * ((a - r) * Real.cos u - (1 + r * a) * Real.sin u)) u := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (-r * x)) (Real.exp (-r * u) * (-r)) u := by
    have hlin : HasDerivAt (fun x ↦ -r * x) (-r) u := by
      simpa using (hasDerivAt_id u).const_mul (-r)
    exact hlin.exp
  have htrig : HasDerivAt (fun x ↦ Real.cos x + a * Real.sin x)
      (-Real.sin u + a * Real.cos u) u :=
    (Real.hasDerivAt_cos u).add ((Real.hasDerivAt_sin u).const_mul a)
  convert hexp.mul htrig using 1
  ring

private lemma tailProfile_lt_one_Ioc_pi {c θ u : ℝ} (hθ : θ < 0)
    (hu : u ∈ Set.Ioc 0 Real.pi) : tailProfile c θ u < 1 := by
  have hom : 0 < om' c := om'_pos c
  let r : ℝ := lam' c / om' c
  let h0 : ℝ → ℝ := fun x ↦ Real.exp (-r * x) * (Real.cos x + r * Real.sin x)
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) Real.pi),
      HasDerivWithinAt h0 (-(1 + r ^ 2) * Real.exp (-r * x) * Real.sin x)
        (interior (Set.Icc (0 : ℝ) Real.pi)) x := by
    intro x _
    have hd := hasDerivAt_tailProfile_aux r r x
    have hsimp : Real.exp (-r * x) * ((r - r) * Real.cos x - (1 + r * r) * Real.sin x) =
        -(1 + r ^ 2) * Real.exp (-r * x) * Real.sin x := by ring
    rw [hsimp] at hd
    exact hd.hasDerivWithinAt
  have hcont : ContinuousOn h0 (Set.Icc 0 Real.pi) := by
    dsimp [h0]
    fun_prop
  have hnonpos : ∀ x ∈ interior (Set.Icc (0 : ℝ) Real.pi),
      -(1 + r ^ 2) * Real.exp (-r * x) * Real.sin x ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
    have hcoeff : 0 ≤ (1 + r ^ 2) * Real.exp (-r * x) := by positivity
    nlinarith
  have hanti : AntitoneOn h0 (Set.Icc 0 Real.pi) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 Real.pi) hcont hderiv hnonpos
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · rw [tailProfile_pi]
    have hexp : 0 < Real.exp (-(lam' c / om' c) * Real.pi) := Real.exp_pos _
    linarith
  · have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu_lt
    have hcoeff_lt : (θ + lam' c) / om' c < r := by
      dsimp [r]
      exact div_lt_div_of_pos_right (by linarith) hom
    have hprof_lt : tailProfile c θ u < h0 u := by
      rw [tailProfile_eq_lam_om]
      dsimp [h0, r]
      refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
      nlinarith
    have hh0_le : h0 u ≤ h0 0 :=
      hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu.1.le, hu.2⟩ hu.1.le
    have hh0_zero : h0 0 = 1 := by simp [h0]
    linarith

/-- At the critical slope `thetaMin c`, `tailProfile c (thetaMin c)` attains `1` at `ω t*(c)`. -/
theorem tailProfile_at_tStar {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    tailProfile c (thetaMin c) (Real.sqrt (2 + c ^ 2) / 2 * tStar c) = 1 := by
  change tailProfile c (thetaMin c) (om' c * tStar c) = 1
  rw [tailProfile_eq_lam_om]
  have hom_ne : om' c ≠ 0 := (om'_pos c).ne'
  have harg : (lam' c / om' c) * (om' c * tStar c) = lam' c * tStar c := by
    field_simp [hom_ne]
  have hmul : Real.exp (2 * lam' c * tStar c) *
      (Real.exp (-(lam' c / om' c) * (om' c * tStar c)) *
        (Real.cos (om' c * tStar c) +
          ((thetaMin c + lam' c) / om' c) * Real.sin (om' c * tStar c))) =
      Real.exp (2 * lam' c * tStar c) * 1 := by
    have hexp : Real.exp (2 * lam' c * tStar c) * Real.exp (-(lam' c / om' c) * (om' c * tStar c)) =
        Real.exp (lam' c * tStar c) := by
      rw [neg_mul, harg, ← Real.exp_add]
      congr 1
      ring
    have hcos : Real.exp (lam' c * tStar c) * Real.cos (om' c * tStar c) =
        lam' c * thetaMin c + 1 := thetaMin_exp_mul_cos hc0 hc2
    have hsin : Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c) =
        om' c * thetaMin c := thetaMin_second_eq hc0 hc2
    have hspec :
        Real.exp (2 * lam' c * tStar c) = thetaMin c ^ 2 + 2 * lam' c * thetaMin c + 1 := by
      calc
        Real.exp (2 * lam' c * tStar c)
            = thetaMin c ^ 2 + Real.sqrt (2 - c ^ 2) * thetaMin c + 1 := thetaMin_spec hc0 hc2
        _ = thetaMin c ^ 2 + 2 * lam' c * thetaMin c + 1 := by rw [two_mul_lam']
    calc
      Real.exp (2 * lam' c * tStar c) *
          (Real.exp (-(lam' c / om' c) * (om' c * tStar c)) *
            (Real.cos (om' c * tStar c) +
              ((thetaMin c + lam' c) / om' c) * Real.sin (om' c * tStar c)))
          = Real.exp (lam' c * tStar c) * Real.cos (om' c * tStar c) +
              ((thetaMin c + lam' c) / om' c) *
                (Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c)) := by
            rw [← mul_assoc, hexp]
            ring
      _ = (lam' c * thetaMin c + 1) + ((thetaMin c + lam' c) / om' c) * (om' c * thetaMin c) := by
            rw [hcos, hsin]
      _ = thetaMin c ^ 2 + 2 * lam' c * thetaMin c + 1 := by
            field_simp [hom_ne]
            ring
      _ = Real.exp (2 * lam' c * tStar c) * 1 := by rw [hspec, mul_one]
  exact mul_left_cancel₀ (Real.exp_pos (2 * lam' c * tStar c)).ne' hmul

private lemma hasDerivAt_tailProfile_thetaMin {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (u : ℝ) :
    HasDerivAt (tailProfile c (thetaMin c))
      ((Real.exp (lam' c * tStar c) / om' c ^ 2) *
        Real.exp (-(lam' c / om' c) * u) * Real.sin (om' c * tStar c - u)) u := by
  let r : ℝ := lam' c / om' c
  let a : ℝ := (thetaMin c + lam' c) / om' c
  have hfn : tailProfile c (thetaMin c) =
      fun x ↦ Real.exp (-r * x) * (Real.cos x + a * Real.sin x) := by
    ext x
    rw [tailProfile_eq_lam_om]
  rw [hfn]
  have hd := hasDerivAt_tailProfile_aux r a u
  have hom_ne : om' c ≠ 0 := (om'_pos c).ne'
  have hsum : lam' c ^ 2 + om' c ^ 2 = 1 := lam'_sq_add_om'_sq hc2
  have har : a - r = thetaMin c / om' c := by
    dsimp [a, r]
    ring
  have h1ra : 1 + r * a = (lam' c * thetaMin c + 1) / om' c ^ 2 := by
    dsimp [a, r]
    calc
      1 + lam' c / om' c * ((thetaMin c + lam' c) / om' c)
          = (lam' c ^ 2 + om' c ^ 2 + lam' c * thetaMin c) / om' c ^ 2 := by
            field_simp [hom_ne]; ring
      _ = (lam' c * thetaMin c + 1) / om' c ^ 2 := by rw [hsum]; ring
  have hsin := thetaMin_second_eq hc0 hc2
  have hcos := thetaMin_exp_mul_cos hc0 hc2
  change Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c) = om' c * thetaMin c at hsin
  have hbrack : (a - r) * Real.cos u - (1 + r * a) * Real.sin u =
      (Real.exp (lam' c * tStar c) / om' c ^ 2) * Real.sin (om' c * tStar c - u) := by
    rw [har, h1ra, Real.sin_sub]
    have hmul : om' c * thetaMin c * Real.cos u - (lam' c * thetaMin c + 1) * Real.sin u =
        Real.exp (lam' c * tStar c) *
          (Real.sin (om' c * tStar c) * Real.cos u - Real.cos (om' c * tStar c) * Real.sin u) := by
      rw [← hsin, ← hcos]
      ring
    calc
      (thetaMin c / om' c) * Real.cos u - ((lam' c * thetaMin c + 1) / om' c ^ 2) * Real.sin u
          = (om' c * thetaMin c * Real.cos u - (lam' c * thetaMin c + 1) * Real.sin u) /
              om' c ^ 2 := by
            field_simp [hom_ne]
      _ = (Real.exp (lam' c * tStar c) *
            (Real.sin (om' c * tStar c) * Real.cos u - Real.cos (om' c * tStar c) * Real.sin u)) /
            om' c ^ 2 := by rw [hmul]
      _ = (Real.exp (lam' c * tStar c) / om' c ^ 2) *
            (Real.sin (om' c * tStar c) * Real.cos u -
              Real.cos (om' c * tStar c) * Real.sin u) := by
            ring
  rw [hbrack] at hd
  convert hd using 1
  ring

private lemma tailProfile_thetaMin_le_one_Icc_pi_two_pi {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    {u : ℝ} (hu : u ∈ Set.Icc Real.pi (2 * Real.pi)) : tailProfile c (thetaMin c) u ≤ 1 := by
  set uStar := om' c * tStar c
  have huStar : uStar ∈ Set.Ioo Real.pi (2 * Real.pi) := tStar_mem_Ioo
  have hcont : Continuous (tailProfile c (thetaMin c)) := by
    have hfn : tailProfile c (thetaMin c) =
        fun x ↦ Real.exp (-(lam' c / om' c) * x) *
          (Real.cos x + ((thetaMin c + lam' c) / om' c) * Real.sin x) := by
      ext x; exact tailProfile_eq_lam_om c (thetaMin c) x
    rw [hfn]
    fun_prop
  have hat : tailProfile c (thetaMin c) uStar = 1 := tailProfile_at_tStar hc0 hc2
  rcases le_or_gt u uStar with hle | hgt
  · have hmono : MonotoneOn (tailProfile c (thetaMin c)) (Set.Icc Real.pi uStar) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc Real.pi uStar)
        hcont.continuousOn (fun x _ ↦ (hasDerivAt_tailProfile_thetaMin hc0 hc2 x).hasDerivWithinAt)
        ?_
      intro x hx
      rw [interior_Icc] at hx
      have h1 : 0 ≤ uStar - x := by linarith [hx.2]
      have h2 : uStar - x ≤ Real.pi := by linarith [hx.1, huStar.2]
      have hsin : 0 ≤ Real.sin (uStar - x) := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      have hcoeff : 0 ≤ (Real.exp (lam' c * tStar c) / om' c ^ 2) *
          Real.exp (-(lam' c / om' c) * x) := by positivity
      exact mul_nonneg hcoeff hsin
    have := hmono ⟨hu.1, hle⟩ ⟨huStar.1.le, le_rfl⟩ hle
    linarith
  · have hanti : AntitoneOn (tailProfile c (thetaMin c)) (Set.Icc uStar (2 * Real.pi)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc uStar (2 * Real.pi))
        hcont.continuousOn (fun x _ ↦ (hasDerivAt_tailProfile_thetaMin hc0 hc2 x).hasDerivWithinAt)
        ?_
      intro x hx
      rw [interior_Icc] at hx
      have h1 : 0 ≤ x - uStar := by linarith [hx.1]
      have h2 : x - uStar ≤ Real.pi := by linarith [hx.2, huStar.1]
      have hsin : 0 ≤ Real.sin (x - uStar) := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      have hsin_neg : Real.sin (uStar - x) ≤ 0 := by
        rw [show uStar - x = -(x - uStar) by ring, Real.sin_neg]
        linarith
      have hcoeff : 0 ≤ (Real.exp (lam' c * tStar c) / om' c ^ 2) *
          Real.exp (-(lam' c / om' c) * x) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff hsin_neg
    have := hanti ⟨le_rfl, huStar.2.le⟩ ⟨hgt.le, hu.2⟩ hgt.le
    linarith

private lemma tailProfile_le_one_Ico_zero_two_pi {c θ u : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hθ : θ < 0) (hmin : thetaMin c ≤ θ) (hu : u ∈ Set.Ico 0 (2 * Real.pi)) :
    tailProfile c θ u ≤ 1 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [tailProfile_zero]
  rcases le_or_gt u Real.pi with hu_le | hu_gt
  · exact (tailProfile_lt_one_Ioc_pi hθ ⟨hu_pos, hu_le⟩).le
  · have hsin : Real.sin u < 0 := sin_neg_of_mem_Ioo_pi_two_pi ⟨hu_gt, hu.2⟩
    have hle : tailProfile c θ u ≤ tailProfile c (thetaMin c) u := by
      rw [tailProfile_eq_lam_om, tailProfile_eq_lam_om]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hdiv : (thetaMin c + lam' c) / om' c ≤ (θ + lam' c) / om' c :=
        div_le_div_of_nonneg_right (by linarith) (om'_pos c).le
      nlinarith
    exact hle.trans (tailProfile_thetaMin_le_one_Icc_pi_two_pi hc0 hc2 ⟨hu_gt.le, hu.2.le⟩)

private lemma exists_two_pi_mul_add {u : ℝ} (hu : 0 ≤ u) :
    ∃ (k : ℕ) (v : ℝ), v ∈ Set.Ico 0 (2 * Real.pi) ∧ u = 2 * Real.pi * k + v := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let z : ℤ := ⌊u / (2 * Real.pi)⌋
  have hz_nonneg : 0 ≤ z := Int.floor_nonneg.mpr (div_nonneg hu h2pi.le)
  let k : ℕ := z.toNat
  have hk_eq : (k : ℝ) = (z : ℝ) := by
    dsimp [k]
    exact_mod_cast Int.toNat_of_nonneg hz_nonneg
  have hle : (k : ℝ) ≤ u / (2 * Real.pi) := by
    rw [hk_eq]
    exact Int.floor_le _
  have hlt : u / (2 * Real.pi) < (k : ℝ) + 1 := by
    rw [hk_eq]
    exact Int.lt_floor_add_one _
  refine ⟨k, u - 2 * Real.pi * k, ⟨?_, ?_⟩, by ring⟩
  · have := (le_div_iff₀ h2pi).mp hle
    linarith
  · have := (div_lt_iff₀ h2pi).mp hlt
    linarith

/-- At the critical slope `thetaMin c`, `tailProfile c (thetaMin c) u ≤ 1` for all `u ≥ 0`. -/
theorem tailProfile_le_one_at_thetaMin {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    ∀ u ≥ 0, tailProfile c (thetaMin c) u ≤ 1 := by
  intro u hu
  obtain ⟨k, v, hv, rfl⟩ := exists_two_pi_mul_add hu
  rw [tailProfile_add_two_pi_mul]
  have hv_le : tailProfile c (thetaMin c) v ≤ 1 :=
    tailProfile_le_one_Ico_zero_two_pi hc0 hc2 (thetaMin_neg hc0 hc2) le_rfl hv
  have hexp_pos : 0 < Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) := Real.exp_pos _
  have hexp_le : Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hcoeff : 0 ≤ (lam' c / om' c) * (2 * Real.pi * k) :=
      mul_nonneg (div_pos (lam'_pos hc2) (om'_pos c)).le (by positivity)
    linarith
  rcases le_or_gt (tailProfile c (thetaMin c) v) 0 with hv0 | hv0
  · have : Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) * tailProfile c (thetaMin c) v ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hv0
    linarith
  · nlinarith

/-- For `0 < c`, `c ^ 2 < 2`, and `θ < 0`, the tail profile remains strictly below `1` for all
`u > 0` (equivalently `z₁(t) > -1` for all `t < t₁`) if and only if `thetaMin c < θ`. -/
theorem tailProfile_lt_one_iff {c θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hθ : θ < 0) :
    (∀ u > 0, tailProfile c θ u < 1) ↔ thetaMin c < θ := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    set uStar := om' c * tStar c
    have huStar : uStar ∈ Set.Ioo Real.pi (2 * Real.pi) := tStar_mem_Ioo
    have huStar_pos : 0 < uStar := lt_trans Real.pi_pos huStar.1
    have hsin : Real.sin uStar < 0 := sin_neg_of_mem_Ioo_pi_two_pi huStar
    have hat : tailProfile c (thetaMin c) uStar = 1 := tailProfile_at_tStar hc0 hc2
    have hle : 1 ≤ tailProfile c θ uStar := by
      rw [← hat, tailProfile_eq_lam_om, tailProfile_eq_lam_om]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hdiv : (θ + lam' c) / om' c ≤ (thetaMin c + lam' c) / om' c :=
        div_le_div_of_nonneg_right (by linarith) (om'_pos c).le
      nlinarith
    linarith [h uStar huStar_pos]
  · intro hmin u hu
    obtain ⟨k, v, hv, rfl⟩ := exists_two_pi_mul_add hu.le
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Nat.cast_zero, mul_zero, zero_add] at hu ⊢
      rcases le_or_gt v Real.pi with hv_le | hv_gt
      · exact tailProfile_lt_one_Ioc_pi hθ ⟨hu, hv_le⟩
      · have hsin : Real.sin v < 0 := sin_neg_of_mem_Ioo_pi_two_pi ⟨hv_gt, hv.2⟩
        have hlt : tailProfile c θ v < tailProfile c (thetaMin c) v := by
          rw [tailProfile_eq_lam_om, tailProfile_eq_lam_om]
          refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
          have hdiv : (thetaMin c + lam' c) / om' c < (θ + lam' c) / om' c :=
            div_lt_div_of_pos_right (by linarith) (om'_pos c)
          nlinarith
        have hle := tailProfile_thetaMin_le_one_Icc_pi_two_pi hc0 hc2 ⟨hv_gt.le, hv.2.le⟩
        linarith
    · rw [tailProfile_add_two_pi_mul]
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hv_le : tailProfile c θ v ≤ 1 :=
        tailProfile_le_one_Ico_zero_two_pi hc0 hc2 hθ hmin.le hv
      have hexp_pos : 0 < Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) := Real.exp_pos _
      have hexp_lt : Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) < 1 := by
        rw [Real.exp_lt_one_iff]
        have hr : 0 < lam' c / om' c := div_pos (lam'_pos hc2) (om'_pos c)
        have hpos : 0 < (lam' c / om' c) * (2 * Real.pi * k) :=
          mul_pos hr (mul_pos (by positivity) hk_pos)
        linarith
      rcases le_or_gt (tailProfile c θ v) 0 with hv0 | hv0
      · have : Real.exp (-(lam' c / om' c) * (2 * Real.pi * k)) * tailProfile c θ v ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hv0
        linarith
      · nlinarith

/-! ### Angle reformulation `phiStar` -/

/-- Auxiliary angle `φ*(c) = ω t*(c) - (3π/2 - \arctan(λ/ω))` used to express `thetaMin c`. -/
@[expose] noncomputable def phiStar (c : ℝ) : ℝ :=
  Real.sqrt (2 + c ^ 2) / 2 * tStar c -
    (Real.pi + Real.pi / 2 -
      Real.arctan ((Real.sqrt (2 - c ^ 2) / 2) / (Real.sqrt (2 + c ^ 2) / 2)))

/-- Definitional equation for `phiStar`. -/
theorem phiStar_def (c : ℝ) :
    phiStar c =
      Real.sqrt (2 + c ^ 2) / 2 * tStar c -
        (Real.pi + Real.pi / 2 -
          Real.arctan ((Real.sqrt (2 - c ^ 2) / 2) / (Real.sqrt (2 + c ^ 2) / 2))) :=
  rfl

private lemma cos_u0 {c : ℝ} (hc2 : c ^ 2 < 2) :
    Real.cos (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c)) = -lam' c := by
  have hom : 0 < om' c := om'_pos c
  have hsq : 1 + (lam' c / om' c) ^ 2 = (1 / om' c) ^ 2 := by
    have hsum : lam' c ^ 2 + om' c ^ 2 = 1 := lam'_sq_add_om'_sq hc2
    field_simp [hom.ne']
    linarith
  have hsqrt : Real.sqrt (1 + (lam' c / om' c) ^ 2) = 1 / om' c := by
    rw [hsq, Real.sqrt_sq (one_div_nonneg.mpr hom.le)]
  have hsin_α : Real.sin (Real.arctan (lam' c / om' c)) = lam' c := by
    rw [Real.sin_arctan, hsqrt]
    field_simp [hom.ne']
  calc
    Real.cos (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c))
        = Real.cos (Real.pi + (Real.pi / 2 - Real.arctan (lam' c / om' c))) := by ring_nf
    _ = Real.cos Real.pi * Real.cos (Real.pi / 2 - Real.arctan (lam' c / om' c)) -
          Real.sin Real.pi * Real.sin (Real.pi / 2 - Real.arctan (lam' c / om' c)) :=
        Real.cos_add _ _
    _ = -Real.cos (Real.pi / 2 - Real.arctan (lam' c / om' c)) := by
        rw [Real.cos_pi, Real.sin_pi]; ring
    _ = -Real.sin (Real.arctan (lam' c / om' c)) := by rw [Real.cos_pi_div_two_sub]
    _ = -lam' c := by rw [hsin_α]

private lemma sin_u0 {c : ℝ} (hc2 : c ^ 2 < 2) :
    Real.sin (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c)) = -om' c := by
  have hom : 0 < om' c := om'_pos c
  have hsq : 1 + (lam' c / om' c) ^ 2 = (1 / om' c) ^ 2 := by
    have hsum : lam' c ^ 2 + om' c ^ 2 = 1 := lam'_sq_add_om'_sq hc2
    field_simp [hom.ne']
    linarith
  have hsqrt : Real.sqrt (1 + (lam' c / om' c) ^ 2) = 1 / om' c := by
    rw [hsq, Real.sqrt_sq (one_div_nonneg.mpr hom.le)]
  have hcos_α : Real.cos (Real.arctan (lam' c / om' c)) = om' c := by
    rw [Real.cos_arctan, hsqrt, one_div_one_div]
  calc
    Real.sin (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c))
        = Real.sin (Real.pi + (Real.pi / 2 - Real.arctan (lam' c / om' c))) := by ring_nf
    _ = Real.sin Real.pi * Real.cos (Real.pi / 2 - Real.arctan (lam' c / om' c)) +
          Real.cos Real.pi * Real.sin (Real.pi / 2 - Real.arctan (lam' c / om' c)) :=
        Real.sin_add _ _
    _ = -Real.sin (Real.pi / 2 - Real.arctan (lam' c / om' c)) := by
        rw [Real.sin_pi, Real.cos_pi]; ring
    _ = -Real.cos (Real.arctan (lam' c / om' c)) := by rw [Real.sin_pi_div_two_sub]
    _ = -om' c := by rw [hcos_α]

private lemma exp_mul_sin_phiStar {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    Real.exp (lam' c * tStar c) * Real.sin (phiStar c) = om' c := by
  rw [phiStar_def]
  change Real.exp (lam' c * tStar c) *
      Real.sin (om' c * tStar c - (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c))) = om' c
  rw [Real.sin_sub, cos_u0 hc2, sin_u0 hc2]
  have hsin := thetaMin_second_eq hc0 hc2
  have hcos := thetaMin_exp_mul_cos hc0 hc2
  change Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c) = om' c * thetaMin c at hsin
  calc
    Real.exp (lam' c * tStar c) *
        (Real.sin (om' c * tStar c) * (-lam' c) - Real.cos (om' c * tStar c) * (-om' c))
        = (Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c)) * (-lam' c) -
            (Real.exp (lam' c * tStar c) * Real.cos (om' c * tStar c)) * (-om' c) := by ring
    _ = (om' c * thetaMin c) * (-lam' c) - (lam' c * thetaMin c + 1) * (-om' c) := by
          rw [hsin, hcos]
    _ = om' c := by ring

private lemma exp_mul_cos_phiStar {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    Real.exp (lam' c * tStar c) * Real.cos (phiStar c) = -thetaMin c - lam' c := by
  rw [phiStar_def]
  change Real.exp (lam' c * tStar c) *
      Real.cos (om' c * tStar c - (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c))) =
    -thetaMin c - lam' c
  rw [Real.cos_sub, cos_u0 hc2, sin_u0 hc2]
  have hsin := thetaMin_second_eq hc0 hc2
  have hcos := thetaMin_exp_mul_cos hc0 hc2
  have hsum : lam' c ^ 2 + om' c ^ 2 = 1 := lam'_sq_add_om'_sq hc2
  change Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c) = om' c * thetaMin c at hsin
  calc
    Real.exp (lam' c * tStar c) *
        (Real.cos (om' c * tStar c) * (-lam' c) + Real.sin (om' c * tStar c) * (-om' c))
        = (Real.exp (lam' c * tStar c) * Real.cos (om' c * tStar c)) * (-lam' c) +
            (Real.exp (lam' c * tStar c) * Real.sin (om' c * tStar c)) * (-om' c) := by ring
    _ = (lam' c * thetaMin c + 1) * (-lam' c) + (om' c * thetaMin c) * (-om' c) := by
          rw [hcos, hsin]
    _ = -thetaMin c - lam' c := by linear_combination -thetaMin c * hsum

/-- The shifted phase `phiStar c` lies in `(0, π / 2)` for `0 < c` and `c ^ 2 < 2`. -/
theorem phiStar_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    phiStar c ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hom : 0 < om' c := om'_pos c
  have hθ : thetaMin c < 0 := thetaMin_neg hc0 hc2
  have hphi_eq :
      phiStar c = Real.arctan (lam' c / om' c) - Real.arctan (tStarArg c (thetaMin c)) := by
    rw [phiStar_def]
    change om' c * tStar c - (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c)) =
      Real.arctan (lam' c / om' c) - Real.arctan (tStarArg c (thetaMin c))
    rw [tStar_def, om'_mul_tStarExpr]
    ring
  have hpos : 0 < phiStar c := by
    rw [hphi_eq, sub_pos, Real.arctan_lt_arctan_iff]
    unfold tStarArg
    have hdiv : 1 / (om' c * thetaMin c) < 0 :=
      div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg hom hθ)
    have hsplit : (lam' c * thetaMin c + 1) / (om' c * thetaMin c) =
        lam' c / om' c + 1 / (om' c * thetaMin c) := by
      field_simp [hom.ne', hθ.ne]
    linarith
  have hlt_pi : phiStar c < Real.pi := by
    rw [phiStar_def]
    have hu : om' c * tStar c < 2 * Real.pi := (tStar_mem_Ioo).2
    have harctan : Real.arctan (lam' c / om' c) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    change om' c * tStar c - (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c)) < Real.pi
    linarith
  have hcos_pos : 0 < Real.cos (phiStar c) := by
    have h1 := exp_mul_cos_phiStar hc0 hc2
    have hlt := thetaMin_lt_neg_sqrt hc0 hc2
    rw [← two_mul_lam'] at hlt
    have hrhs : 0 < -thetaMin c - lam' c := by linarith [lam'_pos hc2]
    have hmul : 0 < Real.exp (lam' c * tStar c) * Real.cos (phiStar c) := h1 ▸ hrhs
    exact pos_of_mul_pos_right hmul (Real.exp_pos _).le
  have hlt_pi_div_two : phiStar c < Real.pi / 2 := by
    by_contra hnot
    push Not at hnot
    have hcos_nonpos : Real.cos (phiStar c) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hnot (by linarith [Real.pi_pos])
    linarith
  exact ⟨hpos, hlt_pi_div_two⟩

/-- Exponential-sine identity satisfied by `phiStar c` for `0 < c` and `c ^ 2 < 2`. -/
theorem phiStar_exp_mul_sin {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    Real.exp ((Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)) *
        (3 * Real.pi / 2 - Real.arctan (Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)) +
          phiStar c)) *
        Real.sin (phiStar c) =
      Real.sqrt (2 + c ^ 2) / 2 := by
  have hom_ne : om' c ≠ 0 := (om'_pos c).ne'
  have harg : (Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)) *
      (3 * Real.pi / 2 - Real.arctan (Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)) +
        phiStar c) =
      lam' c * tStar c := by
    rw [← lam'_div_om', phiStar_def]
    change (lam' c / om' c) *
        (3 * Real.pi / 2 - Real.arctan (lam' c / om' c) +
          (om' c * tStar c - (Real.pi + Real.pi / 2 - Real.arctan (lam' c / om' c)))) =
      lam' c * tStar c
    field_simp [hom_ne]
    ring
  rw [harg]
  exact exp_mul_sin_phiStar hc0 hc2

/-- Exact tangent formula `-thetaMin c = ω / tan (phiStar c) + λ` for `0 < c` and `c ^ 2 < 2`. -/
theorem neg_thetaMin_eq_div_tan_add {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    -thetaMin c =
      (Real.sqrt (2 + c ^ 2) / 2) / Real.tan (phiStar c) + Real.sqrt (2 - c ^ 2) / 2 := by
  change -thetaMin c = om' c / Real.tan (phiStar c) + lam' c
  have hmem := phiStar_mem_Ioo hc0 hc2
  have hsin_pos : 0 < Real.sin (phiStar c) :=
    Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_trans hmem.2 (half_lt_self Real.pi_pos))
  have hsin_eq := exp_mul_sin_phiStar hc0 hc2
  have hcos_eq := exp_mul_cos_phiStar hc0 hc2
  have hexp_ne : Real.exp (lam' c * tStar c) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
  have hratio : Real.cos (phiStar c) / Real.sin (phiStar c) = (-thetaMin c - lam' c) / om' c := by
    calc
      Real.cos (phiStar c) / Real.sin (phiStar c)
          = (Real.exp (lam' c * tStar c) * Real.cos (phiStar c)) /
              (Real.exp (lam' c * tStar c) * Real.sin (phiStar c)) := by
            field_simp [hexp_ne]
      _ = (-thetaMin c - lam' c) / om' c := by rw [hcos_eq, hsin_eq]
  have hmul : Real.cos (phiStar c) * om' c = (-thetaMin c - lam' c) * Real.sin (phiStar c) :=
    (div_eq_div_iff hsin_pos.ne' (om'_pos c).ne').mp hratio
  have hmul' : om' c * Real.cos (phiStar c) / Real.sin (phiStar c) = -thetaMin c - lam' c := by
    calc
      om' c * Real.cos (phiStar c) / Real.sin (phiStar c)
          = (Real.cos (phiStar c) * om' c) / Real.sin (phiStar c) := by ring
      _ = ((-thetaMin c - lam' c) * Real.sin (phiStar c)) / Real.sin (phiStar c) := by
            rw [hmul]
      _ = -thetaMin c - lam' c := mul_div_cancel_right₀ _ hsin_pos.ne'
  linarith

end Papers.arxiv_2501_07940
