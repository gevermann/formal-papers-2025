module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Activation Function Envelopes and Sublinear Activation Predicates

Symmetric activation envelopes `f*` and sublinear activation predicates `(H6)`, `(H6*)`, and `(H6†)`
corresponding to Sections 2 and 3 of `arXiv:2502.11016v1`:

1. One-sided interval extrema (`posIntervalMax`, `negIntervalMin`) and the symmetric envelope
   `activationEnvelope`, proved equal to `sSup (|f ·| '' [-x, x])`, nonnegative, monotone on
   `[0, ∞)`, continuous on `[0, ∞)`, and dominating `|f x|`.
2. Bounded sublinear activation predicate `IsH6Activation` (`(H6)`), general sublinear activation
   predicate `IsH6StarActivation` (`(H6*)`), vanishing at zero (Remark 3.1), and strict/non-strict
   transfer to `activationEnvelope`.
3. Strict Lipschitz activation predicate `IsH6DaggerActivation` (`(H6†)`), automatic continuity,
   and equilibrium-shift transfer to `IsH6StarActivation`.

## Main declarations

* `Papers.arxiv_2502_11016.posIntervalMax`, `Papers.arxiv_2502_11016.negIntervalMin`,
  `Papers.arxiv_2502_11016.activationEnvelope`,
  `Papers.arxiv_2502_11016.activationEnvelope_eq_sSup_abs`,
  `Papers.arxiv_2502_11016.activationEnvelope_zero`,
  `Papers.arxiv_2502_11016.activationEnvelope_nonneg`,
  `Papers.arxiv_2502_11016.monotoneOn_activationEnvelope`,
  `Papers.arxiv_2502_11016.continuousOn_activationEnvelope`,
  `Papers.arxiv_2502_11016.abs_le_activationEnvelope_abs`,
  `Papers.arxiv_2502_11016.activationEnvelope_le_of_abs_le`.
* `Papers.arxiv_2502_11016.IsH6Activation`, `Papers.arxiv_2502_11016.IsH6StarActivation`,
  `Papers.arxiv_2502_11016.IsH6DaggerActivation`,
  `Papers.arxiv_2502_11016.IsH6DaggerActivation.shift_sub_isH6StarActivation`.

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`):
* Equation (1) (`\label{def-f*}`, lines 175–192): `posIntervalMax`, `negIntervalMin`,
  `activationEnvelope` and its monotonicity, continuity, and bounding API.
* Hypotheses `(H6)`, `(H6*)`, Remark 3.1 (lines 245–268): `IsH6Activation`,
  `IsH6StarActivation`, `IsH6Activation.apply_zero`, `IsH6StarActivation.apply_zero`.
* Hypothesis `(H6†)` (lines 678–684, proof lines 704–708): `IsH6DaggerActivation`,
  `IsH6DaggerActivation.shift_sub_isH6StarActivation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open Filter
open scoped Topology

/-- One-sided interval supremum `f_+(x)`, equal to `sSup (f '' [0, x])` for `0 ≤ x` and
`sSup (f '' [x, 0])` for `x < 0`. -/
noncomputable def posIntervalMax (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then sSup (f '' Set.Icc 0 x) else sSup (f '' Set.Icc x 0)

/-- Definitional expansion of `posIntervalMax`. -/
theorem posIntervalMax_def (f : ℝ → ℝ) (x : ℝ) :
    posIntervalMax f x = if 0 ≤ x then sSup (f '' Set.Icc 0 x) else sSup (f '' Set.Icc x 0) := by
  rfl

/-- One-sided interval infimum `f_-(x)`, equal to `sInf (f '' [0, x])` for `0 ≤ x` and
`sInf (f '' [x, 0])` for `x < 0`. -/
noncomputable def negIntervalMin (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then sInf (f '' Set.Icc 0 x) else sInf (f '' Set.Icc x 0)

/-- Definitional expansion of `negIntervalMin`. -/
theorem negIntervalMin_def (f : ℝ → ℝ) (x : ℝ) :
    negIntervalMin f x = if 0 ≤ x then sInf (f '' Set.Icc 0 x) else sInf (f '' Set.Icc x 0) := by
  rfl

/-- Symmetric activation envelope `f*(x) = max(f_+(x), f_+(-x), -f_-(x), -f_-(-x))`. -/
noncomputable def activationEnvelope (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  max (max (posIntervalMax f x) (posIntervalMax f (-x)))
    (max (-negIntervalMin f x) (-negIntervalMin f (-x)))

/-- Definitional expansion of `activationEnvelope`. -/
theorem activationEnvelope_def (f : ℝ → ℝ) (x : ℝ) :
    activationEnvelope f x = max (max (posIntervalMax f x) (posIntervalMax f (-x)))
      (max (-negIntervalMin f x) (-negIntervalMin f (-x))) := by rfl

private lemma posIntervalMax_neg_of_nonneg (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    posIntervalMax f (-x) = sSup (f '' Set.Icc (-x) 0) := by
  rw [posIntervalMax_def]
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hnot : ¬ 0 ≤ -x := by linarith
    simp [hnot]

private lemma negIntervalMin_neg_of_nonneg (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    negIntervalMin f (-x) = sInf (f '' Set.Icc (-x) 0) := by
  rw [negIntervalMin_def]
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hnot : ¬ 0 ≤ -x := by linarith
    simp [hnot]

/-- For a continuous function `f : ℝ → ℝ` and `0 ≤ x`, `activationEnvelope f x` equals
`sSup ((fun u ↦ |f u|) '' Set.Icc (-x) x)`. -/
theorem activationEnvelope_eq_sSup_abs {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : 0 ≤ x) :
    activationEnvelope f x = sSup ((fun u ↦ |f u|) '' Set.Icc (-x) x) := by
  have hp_pos : posIntervalMax f x = sSup (f '' Set.Icc 0 x) := by
    rw [posIntervalMax_def]; simp only [hx, ↓reduceIte]
  have hp_neg : posIntervalMax f (-x) = sSup (f '' Set.Icc (-x) 0) :=
    posIntervalMax_neg_of_nonneg f hx
  have hn_pos : negIntervalMin f x = sInf (f '' Set.Icc 0 x) := by
    rw [negIntervalMin_def]; simp only [hx, ↓reduceIte]
  have hn_neg : negIntervalMin f (-x) = sInf (f '' Set.Icc (-x) 0) :=
    negIntervalMin_neg_of_nonneg f hx
  rw [activationEnvelope_def, hp_pos, hp_neg, hn_pos, hn_neg]
  set S := sSup ((fun u ↦ |f u|) '' Set.Icc (-x) x)
  have hne_symm : ((fun u ↦ |f u|) '' Set.Icc (-x) x).Nonempty :=
    ⟨|f 0|, 0, ⟨by linarith, hx⟩, rfl⟩
  have hbdd_abs : BddAbove ((fun u ↦ |f u|) '' Set.Icc (-x) x) :=
    (isCompact_Icc.image hf.abs).bddAbove
  have hne_r : (f '' Set.Icc 0 x).Nonempty := ⟨f 0, 0, ⟨le_rfl, hx⟩, rfl⟩
  have hne_l : (f '' Set.Icc (-x) 0).Nonempty := ⟨f 0, 0, ⟨by linarith, le_rfl⟩, rfl⟩
  have hbdd_up_r : BddAbove (f '' Set.Icc 0 x) := (isCompact_Icc.image hf).bddAbove
  have hbdd_up_l : BddAbove (f '' Set.Icc (-x) 0) := (isCompact_Icc.image hf).bddAbove
  have hbdd_lo_r : BddBelow (f '' Set.Icc 0 x) := (isCompact_Icc.image hf).bddBelow
  have hbdd_lo_l : BddBelow (f '' Set.Icc (-x) 0) := (isCompact_Icc.image hf).bddBelow
  have h_abs_le (u : ℝ) (hu : u ∈ Set.Icc (-x) x) : |f u| ≤ S :=
    le_csSup hbdd_abs ⟨u, hu, rfl⟩
  refine le_antisymm ?_ ?_
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · refine csSup_le hne_r ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (le_abs_self (f u)).trans (h_abs_le u ⟨by linarith [hu.1], hu.2⟩)
    · refine csSup_le hne_l ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (le_abs_self (f u)).trans (h_abs_le u ⟨hu.1, by linarith [hu.2]⟩)
    · rw [neg_le]
      refine le_csInf hne_r ?_
      rintro _ ⟨u, hu, rfl⟩
      exact neg_le_of_abs_le (h_abs_le u ⟨by linarith [hu.1], hu.2⟩)
    · rw [neg_le]
      refine le_csInf hne_l ?_
      rintro _ ⟨u, hu, rfl⟩
      exact neg_le_of_abs_le (h_abs_le u ⟨hu.1, by linarith [hu.2]⟩)
  · refine csSup_le hne_symm ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt 0 u with hu0 | hu0
    · have hur : u ∈ Set.Icc 0 x := ⟨hu0, hu.2⟩
      have h1 : f u ≤ sSup (f '' Set.Icc 0 x) := le_csSup hbdd_up_r ⟨u, hur, rfl⟩
      have h2 : sInf (f '' Set.Icc 0 x) ≤ f u := csInf_le hbdd_lo_r ⟨u, hur, rfl⟩
      refine abs_le.mpr ⟨?_, h1.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
      have hle : -max (max (sSup (f '' Set.Icc 0 x)) (sSup (f '' Set.Icc (-x) 0)))
          (max (-sInf (f '' Set.Icc 0 x)) (-sInf (f '' Set.Icc (-x) 0))) ≤
          sInf (f '' Set.Icc 0 x) :=
        neg_le.mp ((le_max_left _ _).trans (le_max_right _ _))
      linarith
    · have hul : u ∈ Set.Icc (-x) 0 := ⟨hu.1, hu0.le⟩
      have h1 : f u ≤ sSup (f '' Set.Icc (-x) 0) := le_csSup hbdd_up_l ⟨u, hul, rfl⟩
      have h2 : sInf (f '' Set.Icc (-x) 0) ≤ f u := csInf_le hbdd_lo_l ⟨u, hul, rfl⟩
      refine abs_le.mpr ⟨?_, h1.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
      have hle : -max (max (sSup (f '' Set.Icc 0 x)) (sSup (f '' Set.Icc (-x) 0)))
          (max (-sInf (f '' Set.Icc 0 x)) (-sInf (f '' Set.Icc (-x) 0))) ≤
          sInf (f '' Set.Icc (-x) 0) :=
        neg_le.mp ((le_max_right _ _).trans (le_max_right _ _))
      linarith

/-- If `f 0 = 0`, then `activationEnvelope f 0 = 0`. -/
@[simp]
theorem activationEnvelope_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) : activationEnvelope f 0 = 0 := by
  simp [activationEnvelope_def, posIntervalMax_def, negIntervalMin_def, hf0]

/-- For a continuous function `f : ℝ → ℝ` and `0 ≤ x`, `0 ≤ activationEnvelope f x`. -/
theorem activationEnvelope_nonneg {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ activationEnvelope f x := by
  rw [activationEnvelope_eq_sSup_abs hf hx]
  exact (abs_nonneg (f 0)).trans
    (le_csSup (isCompact_Icc.image hf.abs).bddAbove ⟨0, ⟨by linarith, hx⟩, rfl⟩)

/-- For a continuous function `f : ℝ → ℝ`, `activationEnvelope f` is monotone on `[0, ∞)`. -/
theorem monotoneOn_activationEnvelope {f : ℝ → ℝ} (hf : Continuous f) :
    MonotoneOn (activationEnvelope f) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rw [activationEnvelope_eq_sSup_abs hf hx0, activationEnvelope_eq_sSup_abs hf hy0]
  refine csSup_le_csSup (isCompact_Icc.image hf.abs).bddAbove
    ⟨|f 0|, 0, ⟨by linarith, hx0⟩, rfl⟩ ?_
  exact Set.image_mono fun u hu ↦ ⟨by linarith [hu.1], hu.2.trans hxy⟩

private lemma sSup_abs_sub_le_of_uniform {f : ℝ → ℝ} (hf : Continuous f) {a b R δ ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haR : a ≤ R) (hbR : b ≤ R) (hab : |a - b| < δ)
    (hunif : ∀ u ∈ Set.Icc (-R) R, ∀ v ∈ Set.Icc (-R) R, |u - v| < δ → |(|f u| - |f v|)| < ε) :
    sSup ((fun u ↦ |f u|) '' Set.Icc (-a) a) ≤
      sSup ((fun u ↦ |f u|) '' Set.Icc (-b) b) + ε := by
  have hne_a : ((fun u ↦ |f u|) '' Set.Icc (-a) a).Nonempty := ⟨|f 0|, 0, ⟨by linarith, ha⟩, rfl⟩
  have hbdd_b : BddAbove ((fun u ↦ |f u|) '' Set.Icc (-b) b) :=
    (isCompact_Icc.image hf.abs).bddAbove
  refine csSup_le hne_a ?_
  rintro _ ⟨u, hu, rfl⟩
  let v : ℝ := max (-b) (min b u)
  have hv_mem : v ∈ Set.Icc (-b) b :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have huR : u ∈ Set.Icc (-R) R := ⟨by linarith [hu.1], hu.2.trans haR⟩
  have hvR : v ∈ Set.Icc (-R) R := ⟨by linarith [hv_mem.1], hv_mem.2.trans hbR⟩
  have huv : |u - v| < δ := by
    have hab' := abs_lt.mp hab
    rcases lt_or_ge u (-b) with hlt | hge
    · have hub : u ≤ b := hlt.le.trans (by linarith)
      have hv_eq : v = -b := by dsimp [v]; rw [min_eq_right hub, max_eq_left hlt.le]
      rw [hv_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith⟩
    · rcases le_or_gt u b with hle | hgt
      · have hv_eq : v = u := by dsimp [v]; rw [min_eq_right hle, max_eq_right hge]
        rw [hv_eq, sub_self, abs_zero]; exact (abs_nonneg (a - b)).trans_lt hab
      · have hnegb : -b ≤ b := by linarith
        have hv_eq : v = b := by dsimp [v]; rw [min_eq_left hgt.le, max_eq_right hnegb]
        rw [hv_eq, abs_lt]; exact ⟨by linarith, by linarith [hu.2]⟩
  have hclose := (abs_lt.mp (hunif u huR v hvR huv)).2
  have hv_le : |f v| ≤ sSup ((fun w ↦ |f w|) '' Set.Icc (-b) b) :=
    le_csSup hbdd_b ⟨v, hv_mem, rfl⟩
  linarith

/-- For a continuous function `f : ℝ → ℝ`, `activationEnvelope f` is continuous on `[0, ∞)`. -/
theorem continuousOn_activationEnvelope {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (activationEnvelope f) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hx0 : 0 ≤ x := hx
  let R : ℝ := x + 1
  have huc : UniformContinuousOn (fun u ↦ |f u|) (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.abs.continuousOn
  obtain ⟨δ₁, hδ₁, hunif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun y hy hdist ↦ ?_⟩
  have hy0 : 0 ≤ y := hy
  rw [Real.dist_eq] at hdist ⊢
  rw [activationEnvelope_eq_sSup_abs hf hy0, activationEnvelope_eq_sSup_abs hf hx0]
  have hyx_δ : |y - x| < δ₁ := hdist.trans_le (min_le_left _ _)
  have hxy_δ : |x - y| < δ₁ := by rwa [abs_sub_comm]
  have hyx_1 : |y - x| < 1 := hdist.trans_le (min_le_right _ _)
  have hxR : x ≤ R := by simp [R]
  have hyR : y ≤ R := by linarith [(abs_lt.mp hyx_1).2]
  have hunif' : ∀ u ∈ Set.Icc (-R) R, ∀ v ∈ Set.Icc (-R) R,
      |u - v| < δ₁ → |(|f u| - |f v|)| < ε / 2 := fun u hu v hv huv ↦ by
    simpa [Real.dist_eq] using hunif u hu v hv huv
  have h1 := sSup_abs_sub_le_of_uniform hf hy0 hx0 hyR hxR hyx_δ hunif'
  have h2 := sSup_abs_sub_le_of_uniform hf hx0 hy0 hxR hyR hxy_δ hunif'
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For every continuous `f : ℝ → ℝ` and `x : ℝ`, `|f x| ≤ activationEnvelope f |x|`. -/
theorem abs_le_activationEnvelope_abs {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    |f x| ≤ activationEnvelope f |x| := by
  rw [activationEnvelope_eq_sSup_abs hf (abs_nonneg x)]
  exact le_csSup (isCompact_Icc.image hf.abs).bddAbove ⟨x, ⟨neg_abs_le x, le_abs_self x⟩, rfl⟩

/-- Uniform upper bound `activationEnvelope f x ≤ B` for `0 ≤ x` whenever `|f u| ≤ B` everywhere. -/
theorem activationEnvelope_le_of_abs_le {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f)
    (hB : ∀ u : ℝ, |f u| ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    activationEnvelope f x ≤ B := by
  rw [activationEnvelope_eq_sSup_abs hf hx]
  refine csSup_le ⟨|f 0|, 0, ⟨by linarith, hx⟩, rfl⟩ ?_
  rintro _ ⟨u, _, rfl⟩
  exact hB u

/-- Bounded sublinear activation predicate `(H6)` with constant `L > 0`: `φ` is continuous,
`|φ(u)| ≤ L` for `|u| > 1`, and `|φ(u)| < L * |u|` for `0 < |u| ≤ 1`. -/
def IsH6Activation (φ : ℝ → ℝ) (L : ℝ) : Prop :=
  Continuous φ ∧ 0 < L ∧ (∀ u : ℝ, 1 < |u| → |φ u| ≤ L) ∧
    (∀ u : ℝ, |u| ≤ 1 → u ≠ 0 → |φ u| < L * |u|)

/-- Definitional expansion of `IsH6Activation`. -/
theorem isH6Activation_def (φ : ℝ → ℝ) (L : ℝ) :
    IsH6Activation φ L ↔ Continuous φ ∧ 0 < L ∧ (∀ u : ℝ, 1 < |u| → |φ u| ≤ L) ∧
      (∀ u : ℝ, |u| ≤ 1 → u ≠ 0 → |φ u| < L * |u|) := by rfl

@[simp, grind =]
theorem isH6Activation_iff {φ : ℝ → ℝ} {L : ℝ} :
    IsH6Activation φ L ↔ Continuous φ ∧ 0 < L ∧ (∀ u : ℝ, 1 < |u| → |φ u| ≤ L) ∧
      (∀ u : ℝ, |u| ≤ 1 → u ≠ 0 → |φ u| < L * |u|) := by rfl

/-- Sublinear activation predicate `(H6*)` with constant `L > 0`: `φ` is continuous and
`|φ(u)| < L * |u|` for every `u ≠ 0`. -/
def IsH6StarActivation (φ : ℝ → ℝ) (L : ℝ) : Prop :=
  Continuous φ ∧ 0 < L ∧ ∀ u : ℝ, u ≠ 0 → |φ u| < L * |u|

/-- Definitional expansion of `IsH6StarActivation`. -/
theorem isH6StarActivation_def (φ : ℝ → ℝ) (L : ℝ) :
    IsH6StarActivation φ L ↔ Continuous φ ∧ 0 < L ∧ ∀ u : ℝ, u ≠ 0 → |φ u| < L * |u| := by rfl

@[simp, grind =]
theorem isH6StarActivation_iff {φ : ℝ → ℝ} {L : ℝ} :
    IsH6StarActivation φ L ↔ Continuous φ ∧ 0 < L ∧ ∀ u : ℝ, u ≠ 0 → |φ u| < L * |u| := by rfl

/-- Extract continuity from `IsH6StarActivation`. -/
theorem IsH6StarActivation.continuous {φ : ℝ → ℝ} {L : ℝ} (h : IsH6StarActivation φ L) :
    Continuous φ := h.1

/-- Extract positivity `0 < L` from `IsH6StarActivation`. -/
theorem IsH6StarActivation.pos {φ : ℝ → ℝ} {L : ℝ} (h : IsH6StarActivation φ L) : 0 < L := h.2.1

/-- Every function satisfying `IsH6StarActivation φ L` vanishes at `0`. -/
theorem IsH6StarActivation.apply_zero {φ : ℝ → ℝ} {L : ℝ} (h : IsH6StarActivation φ L) :
    φ 0 = 0 := by
  have hu_tendsto : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont : Tendsto (fun k : ℕ ↦ |φ (1 / ((k : ℝ) + 1))|) atTop (𝓝 |φ 0|) :=
    (h.continuous.abs.tendsto 0).comp hu_tendsto
  have hL : Tendsto (fun k : ℕ ↦ L * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hu_tendsto.const_mul L
  have hzero : Tendsto (fun k : ℕ ↦ |φ (1 / ((k : ℝ) + 1))|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL
      (fun _ ↦ abs_nonneg _) fun k ↦ ?_
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact (h.2.2 _ hk_pos.ne').le.trans_eq (by rw [abs_of_pos hk_pos])
  exact abs_eq_zero.mp (tendsto_nhds_unique hcont hzero)

/-- Non-strict sublinear bound `|φ u| ≤ L * |u|` for all `u : ℝ` under `IsH6StarActivation`. -/
theorem IsH6StarActivation.abs_le_mul {φ : ℝ → ℝ} {L : ℝ} (h : IsH6StarActivation φ L) (u : ℝ) :
    |φ u| ≤ L * |u| := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [h.apply_zero]
  · exact (h.2.2 u hu).le

/-- Every activation satisfying `IsH6Activation φ L` satisfies `IsH6StarActivation φ L`. -/
theorem IsH6Activation.isH6StarActivation {φ : ℝ → ℝ} {L : ℝ} (h : IsH6Activation φ L) :
    IsH6StarActivation φ L := by
  refine ⟨h.1, h.2.1, fun u hu ↦ ?_⟩
  rcases le_or_gt |u| 1 with hle | hgt
  · exact h.2.2.2 u hle hu
  · calc |φ u| ≤ L := h.2.2.1 u hgt
      _ = L * 1 := (mul_one L).symm
      _ < L * |u| := mul_lt_mul_of_pos_left hgt h.2.1

/-- Extract continuity from `IsH6Activation`. -/
theorem IsH6Activation.continuous {φ : ℝ → ℝ} {L : ℝ} (h : IsH6Activation φ L) : Continuous φ := h.1

/-- Extract positivity `0 < L` from `IsH6Activation`. -/
theorem IsH6Activation.pos {φ : ℝ → ℝ} {L : ℝ} (h : IsH6Activation φ L) : 0 < L := h.2.1

/-- Every function satisfying `IsH6Activation φ L` vanishes at `0`. -/
theorem IsH6Activation.apply_zero {φ : ℝ → ℝ} {L : ℝ} (h : IsH6Activation φ L) : φ 0 = 0 :=
  h.isH6StarActivation.apply_zero

/-- Global amplitude bound `|φ u| ≤ L` for all `u : ℝ` under `IsH6Activation φ L`. -/
theorem IsH6Activation.abs_le {φ : ℝ → ℝ} {L : ℝ} (h : IsH6Activation φ L) (u : ℝ) : |φ u| ≤ L := by
  rcases lt_or_ge 1 |u| with hgt | hle
  · exact h.2.2.1 u hgt
  · rcases eq_or_ne u 0 with rfl | hu
    · rw [h.apply_zero, abs_zero]; exact h.pos.le
    · exact (h.2.2.2 u hle hu).le.trans (mul_le_of_le_one_right h.pos.le hle)

/-- Strict sublinear envelope transfer `activationEnvelope φ x < L * x` for `x > 0` under
`IsH6StarActivation φ L`. -/
theorem IsH6StarActivation.activationEnvelope_lt_mul {φ : ℝ → ℝ} {L : ℝ}
    (h : IsH6StarActivation φ L) {x : ℝ} (hx : 0 < x) : activationEnvelope φ x < L * x := by
  rw [activationEnvelope_eq_sSup_abs h.continuous hx.le]
  have hne : (Set.Icc (-x) x).Nonempty := ⟨0, by linarith, hx.le⟩
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne h.continuous.abs.continuousOn
  have hsSup : sSup ((fun u ↦ |φ u|) '' Set.Icc (-x) x) = |φ u₀| := by
    refine le_antisymm (csSup_le ⟨|φ u₀|, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, hfu⟩ ↦ hfu ▸ hmax hu)
      (le_csSup (isCompact_Icc.image h.continuous.abs).bddAbove ⟨u₀, hu₀, rfl⟩)
  rw [hsSup]
  rcases eq_or_ne u₀ 0 with rfl | hu₀_ne
  · rw [h.apply_zero, abs_zero]; exact mul_pos h.pos hx
  · exact (h.2.2 u₀ hu₀_ne).trans_le (mul_le_mul_of_nonneg_left (abs_le.mpr hu₀) h.pos.le)

/-- Non-strict sublinear envelope bound `activationEnvelope φ x ≤ L * x` for `0 ≤ x` under
`IsH6StarActivation φ L`. -/
theorem IsH6StarActivation.activationEnvelope_le_mul {φ : ℝ → ℝ} {L : ℝ}
    (h : IsH6StarActivation φ L) {x : ℝ} (hx : 0 ≤ x) : activationEnvelope φ x ≤ L * x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [activationEnvelope_zero h.apply_zero, mul_zero]
  · exact (h.activationEnvelope_lt_mul hxpos).le

/-- Global envelope bound `activationEnvelope φ x ≤ L` for `0 ≤ x` under `IsH6Activation φ L`. -/
theorem IsH6Activation.activationEnvelope_le {φ : ℝ → ℝ} {L : ℝ} (h : IsH6Activation φ L)
    {x : ℝ} (hx : 0 ≤ x) : activationEnvelope φ x ≤ L :=
  activationEnvelope_le_of_abs_le h.continuous h.abs_le hx

/-- Strict sublinear envelope transfer `activationEnvelope φ x < L * x` for `x > 0` under
`IsH6Activation φ L`. -/
theorem IsH6Activation.activationEnvelope_lt_mul {φ : ℝ → ℝ} {L : ℝ} (h : IsH6Activation φ L)
    {x : ℝ} (hx : 0 < x) : activationEnvelope φ x < L * x :=
  h.isH6StarActivation.activationEnvelope_lt_mul hx

/-- Strict Lipschitz activation predicate `(H6†)` with constant `L > 0`:
`|φ u - φ v| < L * |u - v|` for all `u ≠ v`. -/
def IsH6DaggerActivation (φ : ℝ → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ u v : ℝ, u ≠ v → |φ u - φ v| < L * |u - v|

/-- Definitional expansion of `IsH6DaggerActivation`. -/
theorem isH6DaggerActivation_def (φ : ℝ → ℝ) (L : ℝ) :
    IsH6DaggerActivation φ L ↔ 0 < L ∧ ∀ u v : ℝ, u ≠ v → |φ u - φ v| < L * |u - v| := by rfl

@[simp, grind =]
theorem isH6DaggerActivation_iff {φ : ℝ → ℝ} {L : ℝ} :
    IsH6DaggerActivation φ L ↔ 0 < L ∧ ∀ u v : ℝ, u ≠ v → |φ u - φ v| < L * |u - v| := by rfl

/-- Extract positivity `0 < L` from `IsH6DaggerActivation`. -/
theorem IsH6DaggerActivation.pos {φ : ℝ → ℝ} {L : ℝ} (h : IsH6DaggerActivation φ L) : 0 < L :=
  h.1

/-- Non-strict Lipschitz bound `|φ u - φ v| ≤ L * |u - v|` for all `u, v : ℝ` under
`IsH6DaggerActivation`. -/
theorem IsH6DaggerActivation.abs_sub_le {φ : ℝ → ℝ} {L : ℝ} (h : IsH6DaggerActivation φ L)
    (u v : ℝ) : |φ u - φ v| ≤ L * |u - v| := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · exact (h.2 u v huv).le

/-- Every function satisfying `IsH6DaggerActivation φ L` is continuous on `ℝ`. -/
theorem IsH6DaggerActivation.continuous {φ : ℝ → ℝ} {L : ℝ} (h : IsH6DaggerActivation φ L) :
    Continuous φ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / L, div_pos hε h.pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |φ y - φ x| ≤ L * |y - x| := h.abs_sub_le y x
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy h.pos
    _ = ε := mul_div_cancel₀ ε h.pos.ne'

/-- Shifting a strict Lipschitz activation `(H6†)` around `c : ℝ` yields a function satisfying
`IsH6StarActivation (fun u ↦ φ (u + c) - φ c) L`. -/
theorem IsH6DaggerActivation.shift_sub_isH6StarActivation {φ : ℝ → ℝ} {L : ℝ}
    (h : IsH6DaggerActivation φ L) (c : ℝ) :
    IsH6StarActivation (fun u ↦ φ (u + c) - φ c) L := by
  refine ⟨(h.continuous.comp (continuous_id.add continuous_const)).sub continuous_const, h.pos,
    fun u hu ↦ ?_⟩
  have hne : u + c ≠ c := fun heq ↦ hu (by linarith)
  simpa only [add_sub_cancel_right] using h.2 (u + c) c hne

end Papers.arxiv_2502_11016
