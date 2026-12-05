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

public import Papers.arxiv_2507_03426.ConvexAnalysis
public import Papers.arxiv_2507_03426.Defs
public import Papers.arxiv_2507_03426.FiniteApproximation
public import Papers.arxiv_2507_03426.ResistanceDefs
public import Papers.arxiv_2507_03426.ResistanceMetric

import Mathlib.Analysis.Real.Sqrt

/-!
# Additivity of $t$-Resistance over Serial Circuits

Formalization of Theorems 4.17 (`\label{theorem:additivity serial circuits}`, lines 1875--1940)
and 4.20 (`\label{theorem:additivity serial circuitsII}`, lines 1945--1985) of *Nonlinear
resistance forms* by Simon Puchert and Marcel Schmidt (`arXiv:2507.03426v1`), proved under
standard Lean axioms: nonlinear resistance form structure and $t$-resistance additivity for
glued (`serialCircuitGlued`) and resistor-coupled (`serialCircuitResistor`) serial circuits.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Local Arithmetic, Elementary-Resistance, and Symmetry Helpers -/

private lemma ofReal_add_sub_add_le (u v : ℝ) (e₁ e₂ : ℝ≥0∞) :
    ENNReal.ofReal (u + v) - (e₁ + e₂) ≤ (ENNReal.ofReal u - e₁) + (ENNReal.ofReal v - e₂) :=
  tsub_le_iff_right.mpr <| ENNReal.ofReal_add_le.trans <|
    (add_le_add le_tsub_add le_tsub_add).trans_eq (add_add_add_comm _ _ _ _)

private lemma add_sub_add_eq_of_le {a b c d : ℝ≥0∞} (hac : c ≤ a) (hbd : d ≤ b)
    (hc : c ≠ ⊤) (hd : d ≠ ⊤) : (a + b) - (c + d) = (a - c) + (b - d) := by
  have hsum : (a - c) + (b - d) + (c + d) = a + b := by
    rw [add_add_add_comm, tsub_add_cancel_of_le hac, tsub_add_cancel_of_le hbd]
  rw [← hsum, ENNReal.add_sub_cancel_right (ENNReal.add_ne_top.mpr ⟨hc, hd⟩)]

private lemma exists_nonneg_sub_eq {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞} (h0 : ℰ 0 = 0)
    (t : ℝ) (x y : X) (f : X → ℝ) :
    ∃ g : X → ℝ, 0 ≤ t * (g x - g y) ∧ ℰ g ≤ ENNReal.ofReal (t * (g x - g y)) ∧ ℰ g ≠ ⊤ ∧
      ENNReal.ofReal (t * (f x - f y)) - ℰ f = ENNReal.ofReal (t * (g x - g y)) - ℰ g := by
  by_cases hzero : ENNReal.ofReal (t * (f x - f y)) - ℰ f = 0
  · exact ⟨0, by simp, by simp [h0], by simp [h0], by simp [hzero, h0]⟩
  · have hlt := tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hzero)
    exact ⟨f, (ENNReal.ofReal_pos.mp (bot_le.trans_lt hlt)).le, hlt.le,
      (hlt.trans ENNReal.ofReal_lt_top).ne, rfl⟩

private lemma ofReal_sub_le_elementaryResistance {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    {f : X → ℝ} (hf : ℰ f ≤ 1) (x y : X) :
    ENNReal.ofReal (f x - f y) ≤ elementaryResistance ℰ x y :=
  elementaryResistance_apply ℰ x y ▸
    le_iSup₂ (f := fun g (_ : ℰ g ≤ 1) ↦ ENNReal.ofReal (g x - g y)) f hf

private lemma elementaryResistance_sum_lt_top {X₁ X₂ : Type*} {ℰ : (X₁ ⊕ X₂ → ℝ) → ℝ≥0∞}
    {ℰ₁ : (X₁ → ℝ) → ℝ≥0∞} {ℰ₂ : (X₂ → ℝ) → ℝ≥0∞} (ξ₁ : X₁) (ξ₂ : X₂) (c : ℝ)
    (hR₁ : ∀ x y : X₁, elementaryResistance ℰ₁ x y < ⊤)
    (hR₂ : ∀ x y : X₂, elementaryResistance ℰ₂ x y < ⊤)
    (hsplit : ∀ f : X₁ ⊕ X₂ → ℝ, ℰ f ≤ 1 →
      ℰ₁ (f ∘ Sum.inl) ≤ 1 ∧ ℰ₂ (f ∘ Sum.inr) ≤ 1 ∧ |f (Sum.inl ξ₁) - f (Sum.inr ξ₂)| ≤ c)
    (x y : X₁ ⊕ X₂) : elementaryResistance ℰ x y < ⊤ := by
  have htriple {a b d : ℝ} {A B : ℝ≥0∞} (h : d ≤ a + c + b)
      (ha : ENNReal.ofReal a ≤ A) (hb : ENNReal.ofReal b ≤ B) :
      ENNReal.ofReal d ≤ A + ENNReal.ofReal c + B :=
    (ENNReal.ofReal_le_ofReal h).trans <|
      (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)).trans <|
      add_le_add (add_le_add ha le_rfl) hb
  cases x with
  | inl x₁ =>
    cases y with
    | inl y₁ =>
      exact lt_of_le_of_lt (elementaryResistance_apply .. ▸ iSup₂_le fun f hf ↦
        ofReal_sub_le_elementaryResistance (hsplit f hf).1 x₁ y₁) (hR₁ x₁ y₁)
    | inr x₂ =>
      refine lt_of_le_of_lt (elementaryResistance_apply .. ▸ iSup₂_le fun f hf ↦ ?_)
        (ENNReal.add_lt_top.mpr
          ⟨ENNReal.add_lt_top.mpr ⟨hR₁ x₁ ξ₁, ENNReal.ofReal_lt_top (r := c)⟩, hR₂ ξ₂ x₂⟩)
      obtain ⟨hf₁, hf₂, habs⟩ := hsplit f hf
      exact htriple (by simp only [Function.comp_apply]; linarith [(abs_le.mp habs).2])
        (ofReal_sub_le_elementaryResistance hf₁ x₁ ξ₁)
        (ofReal_sub_le_elementaryResistance hf₂ ξ₂ x₂)
  | inr x₂ =>
    cases y with
    | inl x₁ =>
      refine lt_of_le_of_lt (elementaryResistance_apply .. ▸ iSup₂_le fun f hf ↦ ?_)
        (ENNReal.add_lt_top.mpr
          ⟨ENNReal.add_lt_top.mpr ⟨hR₂ x₂ ξ₂, ENNReal.ofReal_lt_top (r := c)⟩, hR₁ ξ₁ x₁⟩)
      obtain ⟨hf₁, hf₂, habs⟩ := hsplit f hf
      exact htriple (by simp only [Function.comp_apply]; linarith [(abs_le.mp habs).1])
        (ofReal_sub_le_elementaryResistance hf₂ x₂ ξ₂)
        (ofReal_sub_le_elementaryResistance hf₁ ξ₁ x₁)
    | inr y₂ =>
      exact lt_of_le_of_lt (elementaryResistance_apply .. ▸ iSup₂_le fun f hf ↦
        ofReal_sub_le_elementaryResistance (hsplit f hf).2.1 x₂ y₂) (hR₂ x₂ y₂)

private lemma tResistance_comp_equiv {X Y : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (e : Y ≃ X)
    (t : ℝ) (x y : Y) :
    tResistance ℰ t (e x) (e y) = tResistance (fun g ↦ ℰ (g ∘ e.symm)) t x y := by
  rw [tResistance_apply, tResistance_apply]
  refine le_antisymm (iSup_le fun f ↦ ?_) (iSup_le fun g ↦ le_trans (by simp) (le_iSup
    (fun f : X → ℝ ↦ ENNReal.ofReal (t * (f (e x) - f (e y))) - ℰ f) (g ∘ e.symm)))
  exact le_trans (by simp [show (f ∘ e) ∘ e.symm = f by ext z; simp]) (le_iSup
    (fun g : Y → ℝ ↦ ENNReal.ofReal (t * (g x - g y)) - ℰ (g ∘ e.symm)) (f ∘ e))

section SerialCircuitDefs

variable {X₁ X₂ : Type*} {ℰ₁ : (X₁ → ℝ) → ℝ≥0∞} {ℰ₂ : (X₂ → ℝ) → ℝ≥0∞}

private lemma continuous_comp_inl : Continuous (fun f : X₁ ⊕ X₂ → ℝ ↦ f ∘ Sum.inl) :=
  continuous_pi fun x₁ ↦ continuous_apply (Sum.inl x₁)

private lemma continuous_comp_inr : Continuous (fun f : X₁ ⊕ X₂ → ℝ ↦ f ∘ Sum.inr) :=
  continuous_pi fun x₂ ↦ continuous_apply (Sum.inr x₂)

private lemma serialCircuitGlued_comp_swap (ξ₁ : X₁) (ξ₂ : X₂) :
    (fun g ↦ serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ (g ∘ (Equiv.sumComm X₂ X₁).symm)) =
      serialCircuitGlued ℰ₂ ℰ₁ ξ₂ ξ₁ := funext fun g ↦ by
  by_cases h : g (Sum.inl ξ₂) = g (Sum.inr ξ₁)
  · rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ (by simpa using h.symm),
      serialCircuitGlued_of_eq ℰ₂ ℰ₁ ξ₂ ξ₁ h, add_comm]; rfl
  · rw [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ (by simpa [eq_comm] using h),
      serialCircuitGlued_of_ne ℰ₂ ℰ₁ ξ₂ ξ₁ h]

private lemma serialCircuitResistor_comp_swap (ξ₁ : X₁) (ξ₂ : X₂) (ε : ℝ) :
    (fun g ↦ serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε (g ∘ (Equiv.sumComm X₂ X₁).symm)) =
      serialCircuitResistor ℰ₂ ℰ₁ ξ₂ ξ₁ ε := funext fun g ↦ by
  simp only [serialCircuitResistor_apply, Function.comp_apply, Equiv.sumComm_symm,
    Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
  rw [add_comm (ℰ₁ _), abs_sub_comm]; rfl

/-! ### 2. Additivity over Glued Serial Circuits -/

/-- If all constant functions lie in the zero sets of `ℰ₁` and `ℰ₂`, then all constant functions
lie in the zero set of `serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂`. -/
theorem serialCircuitGlued_const_eq_zero (ξ₁ : X₁) (ξ₂ : X₂)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) :
    ∀ c : ℝ, serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ (Function.const (X₁ ⊕ X₂) c) = 0 := fun c ↦ by
  rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ rfl]
  exact show ℰ₁ (Function.const X₁ c) + ℰ₂ (Function.const X₂ c) = 0 by
    rw [hconst₁ c, hconst₂ c, add_zero]

/-- Gluing two nonlinear resistance forms `ℰ₁` and `ℰ₂` at `ξ₁ : X₁` and `ξ₂ : X₂` produces a
nonlinear resistance form `serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂` on `X₁ ⊕ X₂`. -/
theorem isNonlinearResistanceForm_serialCircuitGlued (ξ₁ : X₁) (ξ₂ : X₂)
    (hℰ₁ : IsNonlinearResistanceForm ℰ₁) (hℰ₂ : IsNonlinearResistanceForm ℰ₂) :
    IsNonlinearResistanceForm (serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂) where
  groundedConvex := by
    rw [Convex.isGroundedConvex_iff]
    refine ⟨?_, fun f g a b ha hb hab ↦ ?_⟩
    · rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ rfl]
      exact show ℰ₁ 0 + ℰ₂ 0 = 0 by
        rw [hℰ₁.groundedConvex.map_zero, hℰ₂.groundedConvex.map_zero, add_zero]
    · rcases eq_or_lt_of_le ha with rfl | hapos
      · obtain rfl : b = 1 := by linarith
        simp
      rcases eq_or_lt_of_le hb with rfl | hbpos
      · obtain rfl : a = 1 := by linarith
        simp
      by_cases hf : f (Sum.inl ξ₁) = f (Sum.inr ξ₂)
      · by_cases hg : g (Sum.inl ξ₁) = g (Sum.inr ξ₂)
        · rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ (by simp [hf, hg]),
            serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ hf, serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ hg]
          have hc₁ := hℰ₁.groundedConvex.convex_combo (x := f ∘ Sum.inl) (y := g ∘ Sum.inl)
            ha hb hab
          have hc₂ := hℰ₂.groundedConvex.convex_combo (x := f ∘ Sum.inr) (y := g ∘ Sum.inr)
            ha hb hab
          exact (add_le_add hc₁ hc₂).trans_eq (by ring)
        · rw [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ hg,
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr hbpos).ne', add_top]; exact le_top
      · rw [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ hf,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hapos).ne', top_add]; exact le_top
  lowerSemicontinuous := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
    rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl | hy
    · simp [Set.preimage]
    have hsum := (hℰ₁.lowerSemicontinuous.comp continuous_comp_inl).add
      (hℰ₂.lowerSemicontinuous.comp continuous_comp_inr)
    have hclosed : IsClosed {f : X₁ ⊕ X₂ → ℝ | f (Sum.inl ξ₁) = f (Sum.inr ξ₂)} :=
      isClosed_eq (continuous_apply (Sum.inl ξ₁)) (continuous_apply (Sum.inr ξ₂))
    have hpre : (serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ ⁻¹' Set.Ioi y) =
        {f : X₁ ⊕ X₂ → ℝ | y < ℰ₁ (f ∘ Sum.inl) + ℰ₂ (f ∘ Sum.inr)} ∪
          {f : X₁ ⊕ X₂ → ℝ | f (Sum.inl ξ₁) = f (Sum.inr ξ₂)}ᶜ := by
      ext f; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      by_cases hf : f (Sum.inl ξ₁) = f (Sum.inr ξ₂)
      · simp [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ hf, hf]
      · simp [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ hf, hf, hy]
    exact hpre ▸ (lowerSemicontinuous_iff_isOpen_preimage.mp hsum y).union hclosed.isOpen_compl
  elementaryResistance_lt_top :=
    elementaryResistance_sum_lt_top ξ₁ ξ₂ 0 hℰ₁.elementaryResistance_lt_top
      hℰ₂.elementaryResistance_lt_top fun f hf ↦ by
        have heq : f (Sum.inl ξ₁) = f (Sum.inr ξ₂) := by
          by_contra hne; rw [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ hne] at hf
          exact not_lt_of_ge hf ENNReal.one_lt_top
        rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ heq] at hf
        exact ⟨le_self_add.trans hf, le_add_self.trans hf, by simp [heq]⟩
  operatesOn C hC := by
    have hop₁ := (Convex.operatesOn_iff _ _).mp (hℰ₁.operatesOn hC)
    have hop₂ := (Convex.operatesOn_iff _ _).mp (hℰ₂.operatesOn hC)
    rw [Convex.operatesOn_iff]; intro f g
    by_cases hadd : (f + g) (Sum.inl ξ₁) = (f + g) (Sum.inr ξ₂)
    · by_cases hsub : (f - g) (Sum.inl ξ₁) = (f - g) (Sum.inr ξ₂)
      · have hf : f (Sum.inl ξ₁) = f (Sum.inr ξ₂) := by
          simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub; linarith
        have hg : g (Sum.inl ξ₁) = g (Sum.inr ξ₂) := by
          simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub; linarith
        rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ (by simp [hf, hg]),
          serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ (by simp [hf, hg]),
          serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ hadd, serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ hsub,
          add_add_add_comm, add_add_add_comm (ℰ₁ ((f + g) ∘ Sum.inl))]
        exact add_le_add (hop₁ (f ∘ Sum.inl) (g ∘ Sum.inl)) (hop₂ (f ∘ Sum.inr) (g ∘ Sum.inr))
      · rw [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ hsub, add_top]; exact le_top
    · rw [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ hadd, top_add]; exact le_top

/-- Within the first component `X₁`, the $t$-resistance of `serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂`
coincides with the $t$-resistance of `ℰ₁`. -/
theorem tResistance_serialCircuitGlued_inl_inl (ξ₁ : X₁) (ξ₂ : X₂)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) (t : ℝ) (x₁ y₁ : X₁) :
    tResistance (serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂) t (Sum.inl x₁) (Sum.inl y₁) =
      tResistance ℰ₁ t x₁ y₁ := by
  rw [tResistance_apply, tResistance_apply]
  refine le_antisymm (iSup_le fun f ↦ ?_) (iSup_le fun f₁ ↦ ?_)
  · by_cases hf : f (Sum.inl ξ₁) = f (Sum.inr ξ₂)
    · rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ hf]
      exact (tsub_le_tsub_left le_self_add _).trans <|
        le_iSup (fun g : X₁ → ℝ ↦ ENNReal.ofReal (t * (g x₁ - g y₁)) - ℰ₁ g) (f ∘ Sum.inl)
    · simp [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ hf]
  · let f : X₁ ⊕ X₂ → ℝ := Sum.elim f₁ (Function.const X₂ (f₁ ξ₁))
    have hE : serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ f = ℰ₁ f₁ := by
      rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ (by simp [f]),
        show f ∘ Sum.inl = f₁ by ext x; simp [f],
        show f ∘ Sum.inr = Function.const X₂ (f₁ ξ₁) by ext x; simp [f],
        hconst₂ (f₁ ξ₁), add_zero]
    exact le_trans (le_of_eq (by rw [hE]; rfl)) (le_iSup (fun g : X₁ ⊕ X₂ → ℝ ↦
      ENNReal.ofReal (t * (g (Sum.inl x₁) - g (Sum.inl y₁))) -
        serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ g) f)

/-- Within the second component `X₂`, the $t$-resistance of `serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂`
coincides with the $t$-resistance of `ℰ₂`. -/
theorem tResistance_serialCircuitGlued_inr_inr (ξ₁ : X₁) (ξ₂ : X₂)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0) (t : ℝ) (x₂ y₂ : X₂) :
    tResistance (serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂) t (Sum.inr x₂) (Sum.inr y₂) =
      tResistance ℰ₂ t x₂ y₂ := by
  have h := tResistance_comp_equiv (serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂) (Equiv.sumComm X₂ X₁)
    t (Sum.inl x₂) (Sum.inl y₂)
  rw [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inl, serialCircuitGlued_comp_swap ξ₁ ξ₂] at h
  rw [h, tResistance_serialCircuitGlued_inl_inl ξ₂ ξ₁ hconst₁]

/-- Additivity of $t$-resistance across the gluing point of a glued serial circuit. -/
theorem tResistance_serialCircuitGlued_inl_inr (ξ₁ : X₁) (ξ₂ : X₂)
    (hℰ₁ : IsNonlinearResistanceForm ℰ₁) (hℰ₂ : IsNonlinearResistanceForm ℰ₂)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) (t : ℝ) (x₁ : X₁) (x₂ : X₂) :
    tResistance (serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂) t (Sum.inl x₁) (Sum.inr x₂) =
      tResistance ℰ₁ t x₁ ξ₁ + tResistance ℰ₂ t ξ₂ x₂ := by
  refine le_antisymm ?_ ?_
  · rw [tResistance_apply]; refine iSup_le fun f ↦ ?_
    by_cases hf : f (Sum.inl ξ₁) = f (Sum.inr ξ₂)
    · rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ hf,
        show t * (f (Sum.inl x₁) - f (Sum.inr x₂)) =
          t * ((f ∘ Sum.inl) x₁ - (f ∘ Sum.inl) ξ₁) +
          t * ((f ∘ Sum.inr) ξ₂ - (f ∘ Sum.inr) x₂) by simp only [Function.comp_apply, hf]; ring]
      exact (ofReal_add_sub_add_le _ _ _ _).trans <| add_le_add
        (tResistance_apply ℰ₁ t x₁ ξ₁ ▸
          le_iSup (fun g : X₁ → ℝ ↦ ENNReal.ofReal (t * (g x₁ - g ξ₁)) - ℰ₁ g) (f ∘ Sum.inl))
        (tResistance_apply ℰ₂ t ξ₂ x₂ ▸
          le_iSup (fun g : X₂ → ℝ ↦ ENNReal.ofReal (t * (g ξ₂ - g x₂)) - ℰ₂ g) (f ∘ Sum.inr))
    · simp [serialCircuitGlued_of_ne ℰ₁ ℰ₂ ξ₁ ξ₂ hf]
  · rw [tResistance_apply, tResistance_apply, ENNReal.iSup_add]
    refine iSup_le fun f₁ ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun f₂ ↦ ?_
    obtain ⟨g₁, hu₁, he₁, hfin₁, hval₁⟩ :=
      exists_nonneg_sub_eq hℰ₁.groundedConvex.map_zero t x₁ ξ₁ f₁
    obtain ⟨g₂, hu₂, he₂, hfin₂, hval₂⟩ :=
      exists_nonneg_sub_eq hℰ₂.groundedConvex.map_zero t ξ₂ x₂ f₂
    let f : X₁ ⊕ X₂ → ℝ :=
      Sum.elim (g₁ + Function.const X₁ (-g₁ ξ₁)) (g₂ + Function.const X₂ (-g₂ ξ₂))
    have hE : serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ f = ℰ₁ g₁ + ℰ₂ g₂ := by
      rw [serialCircuitGlued_of_eq ℰ₁ ℰ₂ ξ₁ ξ₂ (by simp [f]),
        show f ∘ Sum.inl = g₁ + Function.const X₁ (-g₁ ξ₁) by ext x; simp [f],
        show f ∘ Sum.inr = g₂ + Function.const X₂ (-g₂ ξ₂) by ext x; simp [f],
        add_const_eq_of_const_eq_zero hℰ₁.groundedConvex hℰ₁.lowerSemicontinuous hconst₁ g₁ _,
        add_const_eq_of_const_eq_zero hℰ₂.groundedConvex hℰ₂.lowerSemicontinuous hconst₂ g₂ _]
    rw [hval₁, hval₂, ← add_sub_add_eq_of_le he₁ he₂ hfin₁ hfin₂, ← ENNReal.ofReal_add hu₁ hu₂,
      ← show t * (f (Sum.inl x₁) - f (Sum.inr x₂)) =
        t * (g₁ x₁ - g₁ ξ₁) + t * (g₂ ξ₂ - g₂ x₂) by simp [f]; ring, ← hE, tResistance_apply]
    exact le_iSup (fun g : X₁ ⊕ X₂ → ℝ ↦
      ENNReal.ofReal (t * (g (Sum.inl x₁) - g (Sum.inr x₂))) -
        serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ g) f

/-- Additivity of $t$-resistance from the second component to the first component across a glued
serial circuit. -/
theorem tResistance_serialCircuitGlued_inr_inl (ξ₁ : X₁) (ξ₂ : X₂)
    (hℰ₁ : IsNonlinearResistanceForm ℰ₁) (hℰ₂ : IsNonlinearResistanceForm ℰ₂)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) (t : ℝ) (x₂ : X₂) (x₁ : X₁) :
    tResistance (serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂) t (Sum.inr x₂) (Sum.inl x₁) =
      tResistance ℰ₂ t x₂ ξ₂ + tResistance ℰ₁ t ξ₁ x₁ := by
  have h := tResistance_comp_equiv (serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂) (Equiv.sumComm X₂ X₁)
    t (Sum.inl x₂) (Sum.inr x₁)
  rw [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, serialCircuitGlued_comp_swap ξ₁ ξ₂] at h
  rw [h, tResistance_serialCircuitGlued_inl_inr ξ₂ ξ₁ hℰ₂ hℰ₁ hconst₂ hconst₁]

/-! ### 3. Additivity over Resistor-Coupled Serial Circuits -/

/-- If all constant functions lie in the zero sets of `ℰ₁` and `ℰ₂`, then all constant functions
lie in the zero set of `serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε`. -/
theorem serialCircuitResistor_const_eq_zero (ξ₁ : X₁) (ξ₂ : X₂) (ε : ℝ)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) :
    ∀ c : ℝ, serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε (Function.const (X₁ ⊕ X₂) c) = 0 := fun c ↦ by
  simp only [serialCircuitResistor_apply, Function.const_apply, sub_self, abs_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ENNReal.ofReal_zero, add_zero]
  exact show ℰ₁ (Function.const X₁ c) + ℰ₂ (Function.const X₂ c) = 0 by
    rw [hconst₁ c, hconst₂ c, add_zero]

/-- Connecting two nonlinear resistance forms `ℰ₁` and `ℰ₂` at `ξ₁ : X₁` and `ξ₂ : X₂` via a
quadratic resistor with parameter `ε > 0` yields a nonlinear resistance form
`serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε` on `X₁ ⊕ X₂`. -/
theorem isNonlinearResistanceForm_serialCircuitResistor (ξ₁ : X₁) (ξ₂ : X₂) {ε : ℝ} (hε : 0 < ε)
    (hℰ₁ : IsNonlinearResistanceForm ℰ₁) (hℰ₂ : IsNonlinearResistanceForm ℰ₂) :
    IsNonlinearResistanceForm (serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε) where
  groundedConvex := by
    rw [Convex.isGroundedConvex_iff]
    refine ⟨?_, fun f g a b ha hb hab ↦ ?_⟩
    · simp only [serialCircuitResistor_apply, Pi.zero_apply, sub_self, abs_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ENNReal.ofReal_zero, add_zero]
      exact show ℰ₁ 0 + ℰ₂ 0 = 0 by
        rw [hℰ₁.groundedConvex.map_zero, hℰ₂.groundedConvex.map_zero, add_zero]
    · simp only [serialCircuitResistor_apply]
      have hres : ENNReal.ofReal (|(a • f + b • g) (Sum.inl ξ₁) -
            (a • f + b • g) (Sum.inr ξ₂)| ^ 2 / (4 * ε)) ≤
          ENNReal.ofReal a * ENNReal.ofReal (|f (Sum.inl ξ₁) - f (Sum.inr ξ₂)| ^ 2 / (4 * ε)) +
          ENNReal.ofReal b *
            ENNReal.ofReal (|g (Sum.inl ξ₁) - g (Sum.inr ξ₂)| ^ 2 / (4 * ε)) := by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq_abs]
        set u := f (Sum.inl ξ₁) - f (Sum.inr ξ₂); set v := g (Sum.inl ξ₁) - g (Sum.inr ξ₂)
        rw [show a * f (Sum.inl ξ₁) + b * g (Sum.inl ξ₁) -
            (a * f (Sum.inr ξ₂) + b * g (Sum.inr ξ₂)) = a * u + b * v by simp only [u, v]; ring]
        have hsq : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
          have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
            rw [show a = 1 - b by linarith]; ring
          nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
        exact (div_le_div_of_nonneg_right hsq (by linarith)).trans_eq (by ring)
      exact (add_le_add (add_le_add
        (hℰ₁.groundedConvex.convex_combo (x := f ∘ Sum.inl) (y := g ∘ Sum.inl) ha hb hab)
        (hℰ₂.groundedConvex.convex_combo (x := f ∘ Sum.inr) (y := g ∘ Sum.inr) ha hb hab))
        hres).trans_eq (by ring)
  lowerSemicontinuous := by
    have hcont : Continuous (fun f : X₁ ⊕ X₂ → ℝ ↦
        ENNReal.ofReal (|f (Sum.inl ξ₁) - f (Sum.inr ξ₂)| ^ 2 / (4 * ε))) := by
      have hdiff : Continuous (fun f : X₁ ⊕ X₂ → ℝ ↦ f (Sum.inl ξ₁) - f (Sum.inr ξ₂)) :=
        (continuous_apply (Sum.inl ξ₁)).sub (continuous_apply (Sum.inr ξ₂))
      exact ENNReal.continuous_ofReal.comp ((hdiff.abs.pow 2).div_const (4 * ε))
    rw [show serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε = fun f ↦ ℰ₁ (f ∘ Sum.inl) + ℰ₂ (f ∘ Sum.inr) +
        ENNReal.ofReal (|f (Sum.inl ξ₁) - f (Sum.inr ξ₂)| ^ 2 / (4 * ε)) from
      funext (serialCircuitResistor_apply ℰ₁ ℰ₂ ξ₁ ξ₂ ε)]
    exact ((hℰ₁.lowerSemicontinuous.comp continuous_comp_inl).add
      (hℰ₂.lowerSemicontinuous.comp continuous_comp_inr)).add hcont.lowerSemicontinuous
  elementaryResistance_lt_top :=
    elementaryResistance_sum_lt_top ξ₁ ξ₂ (2 * Real.sqrt ε) hℰ₁.elementaryResistance_lt_top
      hℰ₂.elementaryResistance_lt_top fun f hf ↦ by
        rw [serialCircuitResistor_apply] at hf
        have hsq : |f (Sum.inl ξ₁) - f (Sum.inr ξ₂)| ^ 2 ≤ (2 * Real.sqrt ε) ^ 2 := by
          have hmul := (div_le_one (by linarith : 0 < 4 * ε)).mp
            (ENNReal.ofReal_le_one.mp (le_add_self.trans hf))
          rwa [mul_pow, Real.sq_sqrt hε.le, show (2 : ℝ) ^ 2 * ε = 4 * ε by ring]
        exact ⟨(le_self_add.trans le_self_add).trans hf, (le_add_self.trans le_self_add).trans hf,
          (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq⟩
  operatesOn C hC := by
    have hop₁ := (Convex.operatesOn_iff _ _).mp (hℰ₁.operatesOn hC)
    have hop₂ := (Convex.operatesOn_iff _ _).mp (hℰ₂.operatesOn hC)
    rw [Convex.operatesOn_iff]; intro f g; simp only [serialCircuitResistor_apply]
    have hres :
        ENNReal.ofReal (|(f + C ∘ g) (Sum.inl ξ₁) - (f + C ∘ g) (Sum.inr ξ₂)| ^ 2 / (4 * ε)) +
        ENNReal.ofReal (|(f - C ∘ g) (Sum.inl ξ₁) - (f - C ∘ g) (Sum.inr ξ₂)| ^ 2 / (4 * ε)) ≤
        ENNReal.ofReal (|(f + g) (Sum.inl ξ₁) - (f + g) (Sum.inr ξ₂)| ^ 2 / (4 * ε)) +
        ENNReal.ofReal (|(f - g) (Sum.inl ξ₁) - (f - g) (Sum.inr ξ₂)| ^ 2 / (4 * ε)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, sq_abs]
      have hlip : (C (g (Sum.inl ξ₁)) - C (g (Sum.inr ξ₂))) ^ 2 ≤
          (g (Sum.inl ξ₁) - g (Sum.inr ξ₂)) ^ 2 := by
        simpa only [sq_abs] using
          sq_le_sq' (neg_le_of_abs_le (hC.abs_sub_le _ _)) (le_of_abs_le (hC.abs_sub_le _ _))
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith [hlip]) (by linarith)
    rw [add_add_add_comm, add_add_add_comm (ℰ₁ ((f + C ∘ g) ∘ Sum.inl)),
      add_add_add_comm (ℰ₁ ((f + g) ∘ Sum.inl) + ℰ₂ ((f + g) ∘ Sum.inr)),
      add_add_add_comm (ℰ₁ ((f + g) ∘ Sum.inl))]
    exact add_le_add (add_le_add (hop₁ (f ∘ Sum.inl) (g ∘ Sum.inl))
      (hop₂ (f ∘ Sum.inr) (g ∘ Sum.inr))) hres

/-- Within the first component `X₁`, the $t$-resistance of `serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε`
coincides with the $t$-resistance of `ℰ₁`. -/
theorem tResistance_serialCircuitResistor_inl_inl (ξ₁ : X₁) (ξ₂ : X₂) (ε : ℝ)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) (t : ℝ) (x₁ y₁ : X₁) :
    tResistance (serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε) t (Sum.inl x₁) (Sum.inl y₁) =
      tResistance ℰ₁ t x₁ y₁ := by
  rw [tResistance_apply, tResistance_apply]
  refine le_antisymm (iSup_le fun f ↦ (tsub_le_tsub_left (serialCircuitResistor_apply .. ▸
      le_self_add.trans le_self_add) _).trans <| le_iSup (fun g : X₁ → ℝ ↦
      ENNReal.ofReal (t * (g x₁ - g y₁)) - ℰ₁ g) (f ∘ Sum.inl)) (iSup_le fun f₁ ↦ ?_)
  let f : X₁ ⊕ X₂ → ℝ := Sum.elim f₁ (Function.const X₂ (f₁ ξ₁))
  have hE : serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε f = ℰ₁ f₁ := by
    simp only [serialCircuitResistor_apply, f, Sum.elim_inl, Sum.elim_inr, Function.const_apply,
      sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      ENNReal.ofReal_zero, add_zero]
    rw [show Sum.elim f₁ (Function.const X₂ (f₁ ξ₁)) ∘ Sum.inl = f₁ by ext x; simp,
      show Sum.elim f₁ (Function.const X₂ (f₁ ξ₁)) ∘ Sum.inr =
        Function.const X₂ (f₁ ξ₁) by ext x; simp, hconst₂ (f₁ ξ₁), add_zero]
  exact le_trans (le_of_eq (by rw [hE]; rfl)) (le_iSup (fun g : X₁ ⊕ X₂ → ℝ ↦
    ENNReal.ofReal (t * (g (Sum.inl x₁) - g (Sum.inl y₁))) -
      serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε g) f)

/-- Within the second component `X₂`, the $t$-resistance of `serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε`
coincides with the $t$-resistance of `ℰ₂`. -/
theorem tResistance_serialCircuitResistor_inr_inr (ξ₁ : X₁) (ξ₂ : X₂) (ε : ℝ)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0) (t : ℝ) (x₂ y₂ : X₂) :
    tResistance (serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε) t (Sum.inr x₂) (Sum.inr y₂) =
      tResistance ℰ₂ t x₂ y₂ := by
  have h := tResistance_comp_equiv (serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε) (Equiv.sumComm X₂ X₁)
    t (Sum.inl x₂) (Sum.inl y₂)
  rw [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inl, serialCircuitResistor_comp_swap] at h
  rw [h, tResistance_serialCircuitResistor_inl_inl ξ₂ ξ₁ ε hconst₁]

private lemma resistor_legendre_le {ε : ℝ} (hε : 0 < ε) (t r : ℝ) :
    ENNReal.ofReal (t * r) - ENNReal.ofReal (|r| ^ 2 / (4 * ε)) ≤ ENNReal.ofReal (ε * t ^ 2) := by
  refine tsub_le_iff_right.mpr ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_; rw [sq_abs]
  have hsq : 0 ≤ (r - 2 * ε * t) ^ 2 / (4 * ε) := by positivity
  have hid : ε * t ^ 2 + r ^ 2 / (4 * ε) - t * r = (r - 2 * ε * t) ^ 2 / (4 * ε) := by
    field_simp [hε.ne']; ring
  linarith

/-- The $t$-resistance directly across the quadratic resistor connecting `ξ₁` and `ξ₂` equals
`ENNReal.ofReal (ε * t ^ 2)`. -/
theorem tResistance_serialCircuitResistor_xi (ξ₁ : X₁) (ξ₂ : X₂) {ε : ℝ} (hε : 0 < ε)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) (t : ℝ) :
    tResistance (serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε) t (Sum.inl ξ₁) (Sum.inr ξ₂) =
      ENNReal.ofReal (ε * t ^ 2) := by
  rw [tResistance_apply]
  refine le_antisymm (iSup_le fun f ↦ (tsub_le_tsub_left (serialCircuitResistor_apply .. ▸
      le_add_self) _).trans (resistor_legendre_le hε t _)) ?_
  let f : X₁ ⊕ X₂ → ℝ := Sum.elim (Function.const X₁ (2 * ε * t)) (Function.const X₂ 0)
  have hE : serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε f = ENNReal.ofReal (ε * t ^ 2) := by
    rw [serialCircuitResistor_apply,
      show f ∘ Sum.inl = Function.const X₁ (2 * ε * t) by ext x; simp [f],
      show f ∘ Sum.inr = Function.const X₂ 0 by ext x; simp [f],
      hconst₁ _, hconst₂ _, zero_add, zero_add]
    congr 1; simp only [f, Sum.elim_inl, Sum.elim_inr, Function.const_apply, sub_zero, sq_abs]
    field_simp [hε.ne']; ring
  have heval : ENNReal.ofReal (t * (f (Sum.inl ξ₁) - f (Sum.inr ξ₂))) -
      serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε f = ENNReal.ofReal (ε * t ^ 2) := by
    rw [hE]; simp only [f, Sum.elim_inl, Sum.elim_inr, Function.const_apply, sub_zero]
    rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
  exact heval ▸ le_iSup (fun g : X₁ ⊕ X₂ → ℝ ↦
    ENNReal.ofReal (t * (g (Sum.inl ξ₁) - g (Sum.inr ξ₂))) -
      serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε g) f

/-- Additivity of $t$-resistance across a resistor-coupled serial circuit: the coupling resistor
adds `ENNReal.ofReal (ε * t ^ 2)` to the sum of the two component resistances. -/
theorem tResistance_serialCircuitResistor_inl_inr (ξ₁ : X₁) (ξ₂ : X₂) {ε : ℝ} (hε : 0 < ε)
    (hℰ₁ : IsNonlinearResistanceForm ℰ₁) (hℰ₂ : IsNonlinearResistanceForm ℰ₂)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) (t : ℝ) (x₁ : X₁) (x₂ : X₂) :
    tResistance (serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε) t (Sum.inl x₁) (Sum.inr x₂) =
      tResistance ℰ₁ t x₁ ξ₁ + tResistance ℰ₂ t ξ₂ x₂ + ENNReal.ofReal (ε * t ^ 2) := by
  refine le_antisymm ?_ ?_
  · rw [tResistance_apply]; refine iSup_le fun f ↦ ?_; rw [serialCircuitResistor_apply]
    set r : ℝ := f (Sum.inl ξ₁) - f (Sum.inr ξ₂)
    rw [show t * (f (Sum.inl x₁) - f (Sum.inr x₂)) =
        (t * ((f ∘ Sum.inl) x₁ - (f ∘ Sum.inl) ξ₁) + t * ((f ∘ Sum.inr) ξ₂ - (f ∘ Sum.inr) x₂)) +
          t * r by simp only [Function.comp_apply, r]; ring]
    refine (ofReal_add_sub_add_le _ _ _ _).trans <| add_le_add ?_ (resistor_legendre_le hε t r)
    exact (ofReal_add_sub_add_le _ _ _ _).trans <| add_le_add
      (tResistance_apply ℰ₁ t x₁ ξ₁ ▸
        le_iSup (fun g : X₁ → ℝ ↦ ENNReal.ofReal (t * (g x₁ - g ξ₁)) - ℰ₁ g) (f ∘ Sum.inl))
      (tResistance_apply ℰ₂ t ξ₂ x₂ ▸
        le_iSup (fun g : X₂ → ℝ ↦ ENNReal.ofReal (t * (g ξ₂ - g x₂)) - ℰ₂ g) (f ∘ Sum.inr))
  · rw [tResistance_apply, tResistance_apply, ENNReal.iSup_add, ENNReal.iSup_add]
    refine iSup_le fun f₁ ↦ ?_; rw [ENNReal.add_iSup, ENNReal.iSup_add]
    refine iSup_le fun f₂ ↦ ?_
    obtain ⟨g₁, hu₁, he₁, hfin₁, hval₁⟩ :=
      exists_nonneg_sub_eq hℰ₁.groundedConvex.map_zero t x₁ ξ₁ f₁
    obtain ⟨g₂, hu₂, he₂, hfin₂, hval₂⟩ :=
      exists_nonneg_sub_eq hℰ₂.groundedConvex.map_zero t ξ₂ x₂ f₂
    let f : X₁ ⊕ X₂ → ℝ :=
      Sum.elim (g₁ + Function.const X₁ (2 * ε * t - g₁ ξ₁)) (g₂ + Function.const X₂ (-g₂ ξ₂))
    have hE : serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε f =
        (ℰ₁ g₁ + ℰ₂ g₂) + ENNReal.ofReal (ε * t ^ 2) := by
      rw [serialCircuitResistor_apply,
        show f ∘ Sum.inl = g₁ + Function.const X₁ (2 * ε * t - g₁ ξ₁) by ext x; simp [f],
        show f ∘ Sum.inr = g₂ + Function.const X₂ (-g₂ ξ₂) by ext x; simp [f],
        add_const_eq_of_const_eq_zero hℰ₁.groundedConvex hℰ₁.lowerSemicontinuous hconst₁ g₁ _,
        add_const_eq_of_const_eq_zero hℰ₂.groundedConvex hℰ₂.lowerSemicontinuous hconst₂ g₂ _]
      congr 2; simp only [f, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Function.const_apply]
      rw [show g₁ ξ₁ + (2 * ε * t - g₁ ξ₁) - (g₂ ξ₂ + -g₂ ξ₂) = 2 * ε * t by ring, sq_abs]
      field_simp [hε.ne']; ring
    rw [hval₁, hval₂,
      ← show ENNReal.ofReal (2 * ε * t ^ 2) - ENNReal.ofReal (ε * t ^ 2) =
        ENNReal.ofReal (ε * t ^ 2) by
        rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring,
      ← add_sub_add_eq_of_le he₁ he₂ hfin₁ hfin₂,
      ← add_sub_add_eq_of_le (add_le_add he₁ he₂)
        (ENNReal.ofReal_le_ofReal (by nlinarith [hε, sq_nonneg t]))
        (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_add hu₁ hu₂, ← ENNReal.ofReal_add (add_nonneg hu₁ hu₂) (by positivity),
      ← show t * (f (Sum.inl x₁) - f (Sum.inr x₂)) =
        (t * (g₁ x₁ - g₁ ξ₁) + t * (g₂ ξ₂ - g₂ x₂)) + 2 * ε * t ^ 2 by simp [f]; ring,
      ← hE, tResistance_apply]
    exact le_iSup (fun g : X₁ ⊕ X₂ → ℝ ↦
      ENNReal.ofReal (t * (g (Sum.inl x₁) - g (Sum.inr x₂))) -
        serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε g) f

/-- Additivity of $t$-resistance from the second component to the first component across a
resistor-coupled serial circuit. -/
theorem tResistance_serialCircuitResistor_inr_inl (ξ₁ : X₁) (ξ₂ : X₂) {ε : ℝ} (hε : 0 < ε)
    (hℰ₁ : IsNonlinearResistanceForm ℰ₁) (hℰ₂ : IsNonlinearResistanceForm ℰ₂)
    (hconst₁ : ∀ c : ℝ, ℰ₁ (Function.const X₁ c) = 0)
    (hconst₂ : ∀ c : ℝ, ℰ₂ (Function.const X₂ c) = 0) (t : ℝ) (x₂ : X₂) (x₁ : X₁) :
    tResistance (serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε) t (Sum.inr x₂) (Sum.inl x₁) =
      tResistance ℰ₂ t x₂ ξ₂ + tResistance ℰ₁ t ξ₁ x₁ + ENNReal.ofReal (ε * t ^ 2) := by
  have h := tResistance_comp_equiv (serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε) (Equiv.sumComm X₂ X₁)
    t (Sum.inl x₂) (Sum.inr x₁)
  rw [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, serialCircuitResistor_comp_swap] at h
  rw [h, tResistance_serialCircuitResistor_inl_inr ξ₂ ξ₁ hε hℰ₂ hℰ₁ hconst₂ hconst₁]

end SerialCircuitDefs

end Papers.arxiv_2507_03426
