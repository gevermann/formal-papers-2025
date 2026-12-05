module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.BetheRoots

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Renormalization Group Flow, String Telescoping, and Two-Hole Density

This module formalizes the one-loop RG beta functions, RG-invariant boundary combination,
dimensional transmutation, four-phase classification, charge BAE unitarity and logarithmic form,
Takahashi string conjugate symmetry and telescoping products, string-hypothesis closure, and the
two-hole spinon excitation root-density formula for the chiral Gross--Neveu boundary-impurity
model.

## Main results

- **RG beta functions, invariants, and phase classification**:
  `bulkBeta`, `boundaryBeta`, `boundaryBeta_lt_zero_iff`, `boundaryBeta_pos_iff`,
  `boundaryBeta_self`, `rgInvariantSq_eq`, `oneLoop_rgInvariant_const`,
  `dimTransmutation_invariant`, `phaseOfDelta`, `rgInvariantSq_nonneg_kondo`,
  `rgInvariantSq_neg_sq_phases`, `impurityPhase_casesOn_sound`, `impurityPhase_witnesses`.
- **Charge BAE unitarity and logarithmic equations**:
  `norm_baeRatio_ofReal`, `baeRatio_real_eq_exp_phaseShift`, `baePair_real_eq_exp_phaseShift`,
  `SatisfiesChargeBAE_norm_eq_one`, `SatisfiesChargeBAE_log_phaseShift`,
  `SatisfiesChargeBAE_arctan`.
- **Takahashi string symmetry, telescoping, and string hypothesis closure**:
  `starRingEnd_takahashiStringRoot`, `prod_takahashiStringRoot_baeRatio`,
  `prod_takahashiStringRoot_baeRatio_add`, `prod_takahashiStringRoot_baeScatteringPair`,
  `prod_takahashiStringRoot_baeScatteringPair_eq_exp`,
  `prod_baeScatteringPair_takahashiStringRoot`,
  `satisfiesStringHypothesis_takahashiStringRoot`, `satisfiesStringHypothesis_cons_boundaryString`,
  `satisfiesStringHypothesis_append`.
- **Two-hole root-density formula (Eq. (S.10))**:
  `fourierTwoHoleShift`, `two_mul_fourierTwoHoleShift_eq`, `fourierTwoHoleShift_zero`,
  `totalSpinZ_twoHole`.

## Source correspondence

- `main.tex`: Main text (`lines 117--153`), Section S.1
  (`lines 401--464`), Section S.2 (`lines 597--613`), and Section S.5 (`lines 1166--1178`).
-/

public section

noncomputable section

open Complex Real Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2508_19330

/-! ### RG Beta Functions, 1-Loop Invariance, and Phase Classification -/

/-- One-loop bulk RG beta function `β(g) = -(2/π) g²` (`main.tex:1166`). -/
def bulkBeta (g : ℝ) : ℝ :=
  -(2 / Real.pi) * g ^ 2

theorem bulkBeta_def (g : ℝ) : bulkBeta g = -(2 / Real.pi) * g ^ 2 := by rfl

/-- Away from `g = 0`, the bulk beta function is strictly negative. -/
theorem bulkBeta_neg {g : ℝ} (hg : g ≠ 0) : bulkBeta g < 0 := by
  rw [bulkBeta_def]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos two_pos Real.pi_pos)) (sq_pos_of_ne_zero hg)

/-- One-loop boundary Kondo beta function `β(J) = -(2/π) J (J - g)`
(`main.tex:434, 578, 1175`). -/
def boundaryBeta (g J : ℝ) : ℝ :=
  -(2 / Real.pi) * J * (J - g)

theorem boundaryBeta_def (g J : ℝ) : boundaryBeta g J = -(2 / Real.pi) * J * (J - g) := by rfl

/-- For `J > 0`, `β(J) < 0` iff `g < J` (strong-coupling Kondo flow). -/
theorem boundaryBeta_lt_zero_iff {g J : ℝ} (hJ : 0 < J) :
    boundaryBeta g J < 0 ↔ g < J := by
  rw [boundaryBeta_def]
  have hc : 0 < (2 / Real.pi) * J := mul_pos (div_pos two_pos Real.pi_pos) hJ
  constructor
  · intro h
    have hpos : 0 < (2 / Real.pi) * J * (J - g) := by linarith
    have hsub : 0 < J - g := (mul_pos_iff_of_pos_left hc).mp hpos
    linarith
  · intro h
    have hpos : 0 < (2 / Real.pi) * J * (J - g) := mul_pos hc (sub_pos.mpr h)
    linarith

/-- For `J > 0`, `β(J) > 0` iff `J < g` (weak-coupling unscreened flow). -/
theorem boundaryBeta_pos_iff {g J : ℝ} (hJ : 0 < J) :
    0 < boundaryBeta g J ↔ J < g := by
  rw [boundaryBeta_def, show -(2 / Real.pi) * J * (J - g) = ((2 / Real.pi) * J) * (g - J) by
    ring]
  have hc : 0 < (2 / Real.pi) * J := mul_pos (div_pos two_pos Real.pi_pos) hJ
  rw [mul_pos_iff_of_pos_left hc]
  exact sub_pos

/-- Along the diagonal `J = g`, the boundary beta function vanishes. -/
theorem boundaryBeta_self (g : ℝ) : boundaryBeta g g = 0 := by
  rw [boundaryBeta_def, sub_self, mul_zero]

/-- Explicit expression for `rgInvariantSq (runningBulkParam g) (runningBoundaryParam J)`
in terms of `(g, J)` (`main.tex:131`). -/
theorem rgInvariantSq_eq {g J : ℝ} (hg : g ≠ 0) (hJ : J ≠ 0) :
    rgInvariantSq (runningBulkParam g) (runningBoundaryParam J) =
      (4 - g ^ 2) ^ 2 / (64 * g ^ 2) -
        (4 - g ^ 2) * (1 - 3 * J ^ 2 / 4) / (8 * g * J) - 1 := by
  rw [rgInvariantSq_def, runningBulkParam_def, runningBoundaryParam_def]
  by_cases hden : 1 - 3 * J ^ 2 / 4 = 0
  · rw [hden, div_zero, div_zero, sub_zero, mul_zero, zero_div, sub_zero]
    field_simp [hg]
    ring
  · field_simp [hg, hJ, hden]
    ring

/-- One-loop RG invariance of `1 / (4 g²) - 1 / (2 g J)` along the coupled RG flow
`g' = -c g²`, `J' = -c J (J - g)`. -/
theorem oneLoop_rgInvariant_const {g J : ℝ → ℝ} {c s : ℝ} (hg_ne : g s ≠ 0) (hJ_ne : J s ≠ 0)
    (hg : HasDerivAt g (-(c * g s ^ 2)) s)
    (hJ : HasDerivAt J (-(c * J s * (J s - g s))) s) :
    HasDerivAt (fun t ↦ 1 / (4 * g t ^ 2) - 1 / (2 * g t * J t)) 0 s := by
  have hg2 : HasDerivAt (fun t ↦ 4 * g t ^ 2) (4 * (2 * g s ^ (2 - 1) * -(c * g s ^ 2))) s :=
    (hg.pow 2).const_mul 4
  have h1 : HasDerivAt (fun t ↦ 1 / (4 * g t ^ 2))
      (-(4 * (2 * g s ^ (2 - 1) * -(c * g s ^ 2))) / (4 * g s ^ 2) ^ 2) s := by
    simpa only [one_div] using hg2.fun_inv (mul_ne_zero four_ne_zero (pow_ne_zero 2 hg_ne))
  have hgJ : HasDerivAt (fun t ↦ 2 * g t * J t)
      (2 * (-(c * g s ^ 2) * J s + g s * -(c * J s * (J s - g s)))) s := by
    simpa only [mul_assoc] using (hg.fun_mul hJ).const_mul 2
  have h2 : HasDerivAt (fun t ↦ 1 / (2 * g t * J t))
      (-(2 * (-(c * g s ^ 2) * J s + g s * -(c * J s * (J s - g s)))) / (2 * g s * J s) ^ 2) s := by
    simpa only [one_div] using hgJ.fun_inv (mul_ne_zero (mul_ne_zero two_ne_zero hg_ne) hJ_ne)
  convert h1.sub h2 using 1
  field_simp [hg_ne, hJ_ne]
  ring

/-- Dimensional transmutation invariance (`main.tex:1168`): if `g'(D) = -g(D)² / D`, then
`d/dD (D * exp (-1 / g(D))) = 0`. -/
theorem dimTransmutation_invariant {g : ℝ → ℝ} {D : ℝ} (hD : D ≠ 0) (hg_ne : g D ≠ 0)
    (hg : HasDerivAt g (-(g D ^ 2) / D) D) :
    HasDerivAt (fun t ↦ t * Real.exp (-1 / g t)) 0 D := by
  have hinv : HasDerivAt (fun t ↦ -1 / g t) (-(-(-(g D ^ 2) / D) / g D ^ 2)) D := by
    simpa only [neg_div, one_div] using (hg.fun_inv hg_ne).fun_neg
  have hexp : HasDerivAt (fun t ↦ Real.exp (-1 / g t))
      (Real.exp (-1 / g D) * -(-(-(g D ^ 2) / D) / g D ^ 2)) D := hinv.exp
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 D := hasDerivAt_id D
  convert hid.mul hexp using 1
  field_simp [hD, hg_ne]
  ring

/-- Canonical phase classifier mapping `δ ≥ 0` (for `d = i δ`) to `ImpurityPhase`. -/
def phaseOfDelta (δ : ℝ) : ImpurityPhase :=
  if δ < 1 / 2 then .kondo
  else if δ < 1 then .ysrI
  else if δ < 3 / 2 then .ysrII
  else .unscreened

theorem phaseOfDelta_def (δ : ℝ) :
    phaseOfDelta δ =
      if δ < 1 / 2 then .kondo
      else if δ < 1 then .ysrI
      else if δ < 3 / 2 then .ysrII
      else .unscreened := by
  rfl

theorem phaseOfDelta_eq_kondo {δ : ℝ} (hδ : δ < 1 / 2) : phaseOfDelta δ = .kondo := by
  rw [phaseOfDelta_def, ite_eq_left_iff.mpr fun h ↦ absurd hδ h]

theorem phaseOfDelta_eq_ysrI {δ : ℝ} (hδ : IsYSRIPhase δ) : phaseOfDelta δ = .ysrI := by
  rw [isYSRIPhase_iff] at hδ
  rw [phaseOfDelta_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_left_iff.mpr (fun h ↦ absurd hδ.2 h)]

theorem phaseOfDelta_eq_ysrII {δ : ℝ} (hδ : IsYSRIIPhase δ) : phaseOfDelta δ = .ysrII := by
  rw [isYSRIIPhase_iff] at hδ
  rw [phaseOfDelta_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ absurd hδ.2 h)]

theorem phaseOfDelta_eq_unscreened {δ : ℝ} (hδ : IsUnscreenedPhase δ) :
    phaseOfDelta δ = .unscreened := by
  rw [isUnscreenedPhase_iff] at hδ
  rw [phaseOfDelta_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]

/-- Every real `d` satisfies `IsKondoParam (d : ℂ)`. -/
theorem isKondoParam_ofReal (d : ℝ) : IsKondoParam (d : ℂ) := by
  rw [isKondoParam_iff]
  exact Or.inl (Complex.ofReal_im d)

/-- Purely imaginary `d = i δ` satisfies `IsKondoParam` iff `0 ≤ δ ∧ δ < 1 / 2`. -/
theorem isKondoParam_I_mul_ofReal_iff (δ : ℝ) :
    IsKondoParam (Complex.I * (δ : ℂ)) ↔ 0 ≤ δ ∧ δ < 1 / 2 := by
  rw [isKondoParam_iff]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Complex.mul_im, one_mul, zero_add, true_and]
  constructor
  · rintro (rfl | h)
    · norm_num
    · exact h
  · intro h
    exact Or.inr h

/-- Nonnegative `rgInvariantSq b c` yields a real Kondo parameter `d` with `d² = rgInvariantSq b c`.
-/
theorem rgInvariantSq_nonneg_kondo {b c : ℝ} (h : 0 ≤ rgInvariantSq b c) :
    ∃ d : ℝ, d ^ 2 = rgInvariantSq b c ∧ IsKondoParam (d : ℂ) :=
  ⟨Real.sqrt (rgInvariantSq b c), Real.sq_sqrt h, isKondoParam_ofReal _⟩

/-- When `rgInvariantSq b c = -δ²` with `δ > 0`, `d = i δ` solves `d² = rgInvariantSq b c` and
classifies the four non-overlapping regimes via `IsKondoParam`, `IsYSRIPhase`, `IsYSRIIPhase`, and
`IsUnscreenedPhase`. -/
theorem rgInvariantSq_neg_sq_phases {b c δ : ℝ} (hδ : 0 < δ) (h : rgInvariantSq b c = -(δ ^ 2)) :
    let d : ℂ := Complex.I * (δ : ℂ)
    d ^ 2 = (rgInvariantSq b c : ℂ) ∧
      (IsKondoParam d ↔ δ < 1 / 2) ∧
      (IsYSRIPhase δ ↔ 1 / 2 < δ ∧ δ < 1) ∧
      (IsYSRIIPhase δ ↔ 1 < δ ∧ δ < 3 / 2) ∧
      (IsUnscreenedPhase δ ↔ 3 / 2 < δ) := by
  refine ⟨?_, ?_, isYSRIPhase_iff δ, isYSRIIPhase_iff δ, isUnscreenedPhase_iff δ⟩
  · rw [h, mul_pow, Complex.I_sq]
    push_cast
    ring
  · rw [isKondoParam_I_mul_ofReal_iff]
    exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hδ.le, hlt⟩⟩

/-- Soundness of `phaseOfDelta` via `ImpurityPhase.casesOn` off the phase transitions
`δ = 1/2, 1, 3/2`. -/
theorem impurityPhase_casesOn_sound {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≠ 1 / 2) (h2 : δ ≠ 1)
    (h3 : δ ≠ 3 / 2) :
    ImpurityPhase.casesOn (phaseOfDelta δ)
      (IsKondoParam (Complex.I * (δ : ℂ)))
      (IsYSRIPhase δ)
      (IsYSRIIPhase δ)
      (IsUnscreenedPhase δ) := by
  rw [phaseOfDelta_def]
  split_ifs with c1 c2 c3
  · exact (isKondoParam_I_mul_ofReal_iff δ).mpr ⟨hδ, c1⟩
  · rw [isYSRIPhase_iff]; exact ⟨lt_of_le_of_ne (not_lt.mp c1) h1.symm, c2⟩
  · rw [isYSRIIPhase_iff]; exact ⟨lt_of_le_of_ne (not_lt.mp c2) h2.symm, c3⟩
  · rw [isUnscreenedPhase_iff]; exact lt_of_le_of_ne (not_lt.mp c3) h3.symm

/-- Pairwise disjointness and exhaustiveness of the four phase predicates on `δ ≥ 0` away from
`{1/2, 1, 3/2}`. -/
theorem impurityPhase_partition {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≠ 1 / 2) (h2 : δ ≠ 1)
    (h3 : δ ≠ 3 / 2) :
    (IsKondoParam (Complex.I * (δ : ℂ)) ∨ IsYSRIPhase δ ∨ IsYSRIIPhase δ ∨
        IsUnscreenedPhase δ) ∧
      ¬ (IsKondoParam (Complex.I * (δ : ℂ)) ∧ IsYSRIPhase δ) ∧
      ¬ (IsKondoParam (Complex.I * (δ : ℂ)) ∧ IsYSRIIPhase δ) ∧
      ¬ (IsKondoParam (Complex.I * (δ : ℂ)) ∧ IsUnscreenedPhase δ) ∧
      ¬ (IsYSRIPhase δ ∧ IsYSRIIPhase δ) ∧
      ¬ (IsYSRIPhase δ ∧ IsUnscreenedPhase δ) ∧
      ¬ (IsYSRIIPhase δ ∧ IsUnscreenedPhase δ) := by
  rw [isKondoParam_I_mul_ofReal_iff, isYSRIPhase_iff, isYSRIIPhase_iff, isUnscreenedPhase_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact Or.inl ⟨hδ, h⟩
    · rcases lt_or_gt_of_ne h2 with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · rcases lt_or_gt_of_ne h3 with h'' | h''
        · exact Or.inr (Or.inr (Or.inl ⟨h', h''⟩))
        · exact Or.inr (Or.inr (Or.inr h''))
  · rintro ⟨⟨_, a⟩, ⟨b, _⟩⟩; linarith
  · rintro ⟨⟨_, a⟩, ⟨b, _⟩⟩; linarith
  · rintro ⟨⟨_, a⟩, b⟩; linarith
  · rintro ⟨⟨_, a⟩, ⟨b, _⟩⟩; linarith
  · rintro ⟨⟨_, a⟩, b⟩; linarith
  · rintro ⟨⟨_, a⟩, b⟩; linarith

/-- Witness realization for all four `ImpurityPhase` constructors via `ImpurityPhase.casesOn`. -/
theorem impurityPhase_witnesses :
    ∀ p : ImpurityPhase, ∃ δ : ℝ, 0 ≤ δ ∧ phaseOfDelta δ = p ∧
      ImpurityPhase.casesOn p
        (IsKondoParam (Complex.I * (δ : ℂ)))
        (IsYSRIPhase δ)
        (IsYSRIIPhase δ)
        (IsUnscreenedPhase δ) := by
  intro p
  cases p with
  | kondo =>
    refine ⟨1 / 4, by norm_num, phaseOfDelta_eq_kondo (by norm_num), ?_⟩
    exact (isKondoParam_I_mul_ofReal_iff (1 / 4)).mpr (by norm_num)
  | ysrI =>
    have h : IsYSRIPhase (3 / 4) := by rw [isYSRIPhase_iff]; norm_num
    exact ⟨3 / 4, by norm_num, phaseOfDelta_eq_ysrI h, h⟩
  | ysrII =>
    have h : IsYSRIIPhase (5 / 4) := by rw [isYSRIIPhase_iff]; norm_num
    exact ⟨5 / 4, by norm_num, phaseOfDelta_eq_ysrII h, h⟩
  | unscreened =>
    have h : IsUnscreenedPhase 2 := by rw [isUnscreenedPhase_iff]; norm_num
    exact ⟨2, by norm_num, phaseOfDelta_eq_unscreened h, h⟩

/-! ### Charge BAE Unitarity and Logarithmic Form -/

/-- For real `x, a` not both zero, `‖baeRatio x a‖ = 1`. -/
theorem norm_baeRatio_ofReal {x a : ℝ} (h : x ≠ 0 ∨ a ≠ 0) :
    ‖baeRatio (x : ℂ) (a : ℂ)‖ = 1 := by
  rw [baeRatio_def]
  let z : ℂ := (x : ℂ) + Complex.I * (a : ℂ)
  have hz_ne : z ≠ 0 := by
    intro hz
    have hre : z.re = 0 := by rw [hz]; rfl
    have him : z.im = 0 := by rw [hz]; rfl
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add] at hre him
    rcases h with hx | ha
    · exact hx hre
    · exact ha him
  have hstar : (x : ℂ) - Complex.I * (a : ℂ) = starRingEnd ℂ z := by
    simp [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  change ‖z / ((x : ℂ) - Complex.I * (a : ℂ))‖ = 1
  rw [hstar, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz_ne)]

/-- For real `x` and `α ≠ 0`, `baeRatio x (α / 2) = -exp (I * phaseShift α x)`. -/
theorem baeRatio_real_eq_exp_phaseShift {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    baeRatio (x : ℂ) ((α : ℂ) / 2) = -Complex.exp (Complex.I * (phaseShift α x : ℂ)) := by
  let θ : ℝ := Real.arctan (2 * x / α)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have htan : Real.sin θ / Real.cos θ = 2 * x / α := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hx : (x : ℂ) = ((α : ℂ) / (2 * (Real.cos θ : ℂ))) * (Real.sin θ : ℂ) := by
    have hx_real : x = (α / (2 * Real.cos θ)) * Real.sin θ := by
      field_simp [hα, hcos_pos.ne'] at htan ⊢
      linarith
    exact_mod_cast hx_real
  have hnum : (x : ℂ) + Complex.I * ((α : ℂ) / 2) =
      (Complex.I * (α : ℂ) / (2 * (Real.cos θ : ℂ))) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [hx, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have htrig : ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) =
        Complex.cos (θ : ℂ) + -Complex.sin (θ : ℂ) * Complex.I := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg, neg_mul]
    rw [← htrig]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((α : ℂ) / (2 * (Real.cos θ : ℂ))) * (Real.sin θ : ℂ) + Complex.I * ((α : ℂ) / 2)
        = ((α : ℂ) / (2 * (Real.cos θ : ℂ))) *
            ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) := by
          field_simp [hcos_ne]
      _ = (Complex.I * (α : ℂ) / (2 * (Real.cos θ : ℂ))) *
            ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) := by
          calc
            ((α : ℂ) / (2 * (Real.cos θ : ℂ))) *
                ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))
              = ((α : ℂ) / (2 * (Real.cos θ : ℂ))) *
                  (-((Complex.I * Complex.I) * (Real.sin θ : ℂ)) +
                    Complex.I * (Real.cos θ : ℂ)) := by rw [hI2]; ring
            _ = (Complex.I * (α : ℂ) / (2 * (Real.cos θ : ℂ))) *
                  ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) := by ring
  have hden : (x : ℂ) - Complex.I * ((α : ℂ) / 2) =
      -(Complex.I * (α : ℂ) / (2 * (Real.cos θ : ℂ))) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hx, Complex.exp_mul_I]
    have htrig : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
        Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [← htrig]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((α : ℂ) / (2 * (Real.cos θ : ℂ))) * (Real.sin θ : ℂ) - Complex.I * ((α : ℂ) / 2)
        = ((α : ℂ) / (2 * (Real.cos θ : ℂ))) *
            ((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) := by
          field_simp [hcos_ne]
      _ = -(Complex.I * (α : ℂ) / (2 * (Real.cos θ : ℂ))) *
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
          calc
            ((α : ℂ) / (2 * (Real.cos θ : ℂ))) *
                ((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ))
              = ((α : ℂ) / (2 * (Real.cos θ : ℂ))) *
                  (-((Complex.I * Complex.I) * (Real.sin θ : ℂ)) -
                    Complex.I * (Real.cos θ : ℂ)) := by rw [hI2]; ring
            _ = -(Complex.I * (α : ℂ) / (2 * (Real.cos θ : ℂ))) *
                  ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by ring
  have hpref_ne : Complex.I * (α : ℂ) / (2 * (Real.cos θ : ℂ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα))
      (mul_ne_zero two_ne_zero hcos_ne)
  rw [baeRatio_def, hnum, hden, neg_mul, div_neg, mul_div_mul_left _ _ hpref_ne,
    ← Complex.exp_sub, phaseShift_apply_ne hα]
  congr 2
  push_cast
  ring

/-- For real `b, λ`, `baePair b λ = exp (I * (Θ₁(b + λ) + Θ₁(b - λ)))`. -/
theorem baePair_real_eq_exp_phaseShift (b lam : ℝ) :
    baePair (b : ℂ) (lam : ℂ) =
      Complex.exp (Complex.I * ((phaseShift 1 (b + lam) + phaseShift 1 (b - lam) : ℝ) : ℂ)) := by
  rw [baePair_def]
  have h1 := baeRatio_real_eq_exp_phaseShift one_ne_zero (b + lam)
  have h2 := baeRatio_real_eq_exp_phaseShift one_ne_zero (b - lam)
  simp only [Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_sub] at h1 h2
  rw [h1, h2, neg_mul_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For any real `z, a`, `‖baePair z a‖ = 1`. -/
theorem norm_baePair_ofReal (z a : ℝ) : ‖baePair (z : ℂ) (a : ℂ)‖ = 1 := by
  rw [baePair_def, norm_mul]
  have h1 : ‖baeRatio ((z + a : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)‖ = 1 :=
    norm_baeRatio_ofReal (Or.inr (by norm_num))
  have h2 : ‖baeRatio ((z - a : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)‖ = 1 :=
    norm_baeRatio_ofReal (Or.inr (by norm_num))
  push_cast at h1 h2
  rw [h1, h2, one_mul]

/-- Unitarity of the charge-BAE product for real `b` and real spin rapidities `lam`. -/
theorem norm_prod_baePair_ofReal {M : ℕ} (b : ℝ) (lam : Fin M → ℝ) :
    ‖∏ α : Fin M, baePair (b : ℂ) (lam α : ℂ)‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun α _ ↦ norm_baePair_ofReal b (lam α)

/-- Unitarity of `SatisfiesChargeBAE` for real `b` and real spin rapidities `lam` (`main.tex:117`).
-/
theorem SatisfiesChargeBAE_norm_eq_one {N M : ℕ} {L b : ℝ} {k : Fin N → ℝ} {lam : Fin M → ℝ}
    (hbae : SatisfiesChargeBAE N M L (b : ℂ) k (fun α ↦ (lam α : ℂ))) :
    (∀ j : Fin N, ‖Complex.exp (-2 * Complex.I * (k j : ℂ) * (L : ℂ))‖ = 1) ∧
      ‖∏ α : Fin M, baePair (b : ℂ) (lam α : ℂ)‖ = 1 := by
  rw [satisfiesChargeBAE_iff] at hbae
  refine ⟨fun j ↦ ?_, norm_prod_baePair_ofReal b lam⟩
  rw [hbae j]
  exact norm_prod_baePair_ofReal b lam

/-- Logarithmic charge BAE in terms of `phaseShift 1` (`main.tex:436`). -/
theorem SatisfiesChargeBAE_log_phaseShift {N M : ℕ} {L b : ℝ} {k : Fin N → ℝ} {lam : Fin M → ℝ}
    (hbae : SatisfiesChargeBAE N M L (b : ℂ) k (fun α ↦ (lam α : ℂ))) :
    ∃ n : Fin N → ℤ, ∀ j : Fin N,
      -2 * k j * L = 2 * Real.pi * (n j : ℝ) +
        ∑ α : Fin M, (phaseShift 1 (b + lam α) + phaseShift 1 (b - lam α)) := by
  rw [satisfiesChargeBAE_iff] at hbae
  have hex : ∀ j : Fin N, ∃ m : ℤ,
      -2 * k j * L = 2 * Real.pi * (m : ℝ) +
        ∑ α : Fin M, (phaseShift 1 (b + lam α) + phaseShift 1 (b - lam α)) := by
    intro j
    have hj := hbae j
    have hprod : (∏ α : Fin M, baePair (b : ℂ) (lam α : ℂ)) =
        Complex.exp (Complex.I *
          ((∑ α : Fin M, (phaseShift 1 (b + lam α) + phaseShift 1 (b - lam α)) : ℝ) : ℂ)) := by
      simp_rw [baePair_real_eq_exp_phaseShift, ← Complex.exp_sum, ← Finset.mul_sum,
        ← Complex.ofReal_sum]
    rw [hprod, Complex.exp_eq_exp_iff_exists_int] at hj
    obtain ⟨m, hm⟩ := hj
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    have hl : (-2 * Complex.I * (k j : ℂ) * (L : ℂ)).im = -2 * k j * L := by
      have hre : (-2 * Complex.I * (k j : ℂ) * (L : ℂ)) =
          ((-2 * k j * L : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hre]; simp
    have hr : (Complex.I *
        ((∑ α : Fin M, (phaseShift 1 (b + lam α) + phaseShift 1 (b - lam α)) : ℝ) : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        ∑ α : Fin M, (phaseShift 1 (b + lam α) + phaseShift 1 (b - lam α)) +
          (m : ℝ) * (2 * Real.pi) := by
      have hre : Complex.I *
          ((∑ α : Fin M, (phaseShift 1 (b + lam α) + phaseShift 1 (b - lam α)) : ℝ) : ℂ) +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          ((∑ α : Fin M, (phaseShift 1 (b + lam α) + phaseShift 1 (b - lam α)) +
            (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hre]; simp
    rw [hl, hr] at him
    linarith
  exact ⟨fun j ↦ Classical.choose (hex j), fun j ↦ Classical.choose_spec (hex j)⟩

/-- Logarithmic charge BAE in `arctan` form, Eq. (S.5) (`main.tex:436`). -/
theorem SatisfiesChargeBAE_arctan {N M : ℕ} {L b : ℝ} (hL : L ≠ 0) {k : Fin N → ℝ}
    {lam : Fin M → ℝ} (hbae : SatisfiesChargeBAE N M L (b : ℂ) k (fun α ↦ (lam α : ℂ))) :
    ∃ n : Fin N → ℤ, ∀ j : Fin N,
      k j = Real.pi * (n j : ℝ) / L +
        (1 / L) * ∑ α : Fin M, (Real.arctan (2 * (b + lam α)) + Real.arctan (2 * (b - lam α))) := by
  obtain ⟨m, hm⟩ := SatisfiesChargeBAE_log_phaseShift hbae
  refine ⟨fun j ↦ -(m j), fun j ↦ ?_⟩
  have hj := hm j
  simp only [phaseShift_apply_ne one_ne_zero, div_one] at hj
  have hsum : ∑ α : Fin M,
      (-2 * Real.arctan (2 * (b + lam α)) + -2 * Real.arctan (2 * (b - lam α))) =
      -2 * ∑ α : Fin M, (Real.arctan (2 * (b + lam α)) + Real.arctan (2 * (b - lam α))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hsum] at hj
  push_cast
  field_simp [hL]
  linarith

/-! ### Takahashi String Symmetry, Telescoping, and Closure -/

/-- Complex conjugation reverses the index within a Takahashi `n`-string. -/
theorem starRingEnd_takahashiStringRoot (Λ : ℝ) (n : ℕ) (j : Fin n) :
    starRingEnd ℂ (takahashiStringRoot Λ n j) = takahashiStringRoot Λ n (Fin.rev j) := by
  rw [takahashiStringRoot_def, takahashiStringRoot_def]
  have hrev : (((Fin.rev j).val : ℂ) + 1) = (n : ℂ) - (j.val : ℂ) := by
    have hj : j.val + 1 ≤ n := j.isLt
    rw [Fin.val_rev, Nat.cast_sub hj]
    push_cast
    ring
  rw [hrev]
  simp only [map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sub,
    map_natCast, map_one]
  ring

/-- Negating a Takahashi string root negates the center and reverses the index. -/
theorem neg_takahashiStringRoot (Λ : ℝ) (n : ℕ) (j : Fin n) :
    -takahashiStringRoot Λ n j = takahashiStringRoot (-Λ) n (Fin.rev j) := by
  rw [takahashiStringRoot_def, takahashiStringRoot_def]
  have hrev : (((Fin.rev j).val : ℂ) + 1) = (n : ℂ) - (j.val : ℂ) := by
    have hj : j.val + 1 ≤ n := j.isLt
    rw [Fin.val_rev, Nat.cast_sub hj]
    push_cast
    ring
  rw [hrev]
  push_cast
  ring

private theorem prod_div_succ_range {f : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ j : ℕ, j < n → f j ≠ 0) :
    (∏ j ∈ Finset.range n, f (j + 1) / f j) = f n / f 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hk := ih (by omega) fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      rw [Finset.prod_range_succ, hk]
      have hne : f (m + 1) ≠ 0 := h (m + 1) (by omega)
      field_simp [hne]

private theorem prod_div_pred_range {g : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ j : ℕ, j < n → g (j + 1) ≠ 0) :
    (∏ j ∈ Finset.range n, g j / g (j + 1)) = g 0 / g n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hk := ih (by omega) fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      rw [Finset.prod_range_succ, hk]
      have hne : g (m + 1) ≠ 0 := h m (by omega)
      field_simp [hne]

/-- Telescoping of `∏ j : Fin n, baeRatio (z - takahashiStringRoot Λ n j) (1 / 2)`
to `baeRatio (z - Λ) (n / 2)`. -/
theorem prod_takahashiStringRoot_baeRatio {z : ℂ} {Λ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hden : ∀ j : Fin n, z - takahashiStringRoot Λ n j - Complex.I / 2 ≠ 0) :
    (∏ j : Fin n, baeRatio (z - takahashiStringRoot Λ n j) (1 / 2)) =
      baeRatio (z - (Λ : ℂ)) ((n : ℂ) / 2) := by
  let f : ℕ → ℂ := fun j ↦ z - (Λ : ℂ) + (Complex.I / 2) * (2 * (j : ℂ) - (n : ℂ))
  have hfac : ∀ j : Fin n,
      baeRatio (z - takahashiStringRoot Λ n j) (1 / 2) = f (j.val + 1) / f j.val := by
    intro j
    rw [baeRatio_def, takahashiStringRoot_def]
    dsimp [f]
    congr 1 <;> push_cast <;> ring
  have hne : ∀ j : ℕ, j < n → f j ≠ 0 := by
    intro j hj
    have hd := hden ⟨j, hj⟩
    convert hd using 1
    rw [takahashiStringRoot_def]
    dsimp [f]
    ring
  simp_rw [hfac]
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ f (j + 1) / f j) n, prod_div_succ_range hn hne,
    baeRatio_def]
  dsimp [f]
  congr 1 <;> ring

/-- Telescoping of `∏ j : Fin n, baeRatio (takahashiStringRoot Λ n j + (b : ℂ)) (1 / 2)`
to `baeRatio (Λ + b) (n / 2)`. -/
theorem prod_takahashiStringRoot_baeRatio_add {b Λ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hden : ∀ j : Fin n, takahashiStringRoot Λ n j + (b : ℂ) - Complex.I / 2 ≠ 0) :
    (∏ j : Fin n, baeRatio (takahashiStringRoot Λ n j + (b : ℂ)) (1 / 2)) =
      baeRatio ((Λ + b : ℝ) : ℂ) ((n : ℂ) / 2) := by
  let g : ℕ → ℂ := fun j ↦ ((Λ + b : ℝ) : ℂ) + (Complex.I / 2) * ((n : ℂ) - 2 * (j : ℂ))
  have hfac : ∀ j : Fin n,
      baeRatio (takahashiStringRoot Λ n j + (b : ℂ)) (1 / 2) = g j.val / g (j.val + 1) := by
    intro j
    rw [baeRatio_def, takahashiStringRoot_def]
    dsimp [g]
    congr 1 <;> push_cast <;> ring
  have hne : ∀ j : ℕ, j < n → g (j + 1) ≠ 0 := by
    intro j hj
    have hd := hden ⟨j, hj⟩
    convert hd using 1
    rw [takahashiStringRoot_def]
    dsimp [g]
    push_cast
    ring
  simp_rw [hfac]
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ g j / g (j + 1)) n, prod_div_pred_range hn hne,
    baeRatio_def]
  dsimp [g]
  congr 1 <;> ring

private theorem prod_div_add_two_range {h : ℕ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hne : ∀ k : ℕ, k ≤ m → h k ≠ 0) :
    (∏ k ∈ Finset.range m, h (k + 2) / h k) = (h m * h (m + 1)) / (h 0 * h 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Finset.range_one, Finset.prod_singleton, zero_add]
      have h1 : h 1 ≠ 0 := hne 1 le_rfl
      have h0 : h 0 ≠ 0 := hne 0 (by omega)
      field_simp [h0, h1]
    | succ q =>
      have ih' := ih (by omega) fun r hr ↦ hne r (by omega)
      rw [Finset.prod_range_succ, ih']
      have hne_q : h (q + 1) ≠ 0 := hne (q + 1) (by omega)
      have hne_0 : h 0 ≠ 0 := hne 0 (by omega)
      have hne_1 : h 1 ≠ 0 := hne 1 (by omega)
      field_simp [hne_q, hne_0, hne_1]

private theorem prod_takahashiStringRoot_baeScatteringPair_le {Λ₁ Λ₂ : ℝ} {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m)
    (hden : ∀ r : ℤ, -(n + m : ℤ) ≤ r → r ≤ (n + m : ℤ) →
      ((Λ₁ - Λ₂ : ℝ) : ℂ) + (Complex.I / 2) * (r : ℂ) ≠ 0) :
    (∏ j : Fin n, ∏ k : Fin m,
        baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot Λ₂ m k) 1) =
      if n = m then
        (∏ j ∈ Finset.Ico 1 n,
            baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((2 * j : ℕ) : ℂ) / 2) ^ 2) *
          baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((2 * n : ℕ) : ℂ) / 2)
      else
        let a := Int.natAbs ((n : ℤ) - (m : ℤ))
        baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) ((a : ℂ) / 2) *
          (∏ j ∈ Finset.Ico 1 (min n m),
            baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((a + 2 * j : ℕ) : ℂ) / 2) ^ 2) *
          baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((n + m : ℕ) : ℂ) / 2) := by
  let x : ℝ := Λ₁ - Λ₂
  let P : ℤ → ℂ := fun r ↦ (x : ℂ) + (Complex.I / 2) * (r : ℂ)
  have hm : 1 ≤ m := le_trans hn hnm
  have hinner : ∀ j : Fin n,
      (∏ k : Fin m, baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot Λ₂ m k) 1) =
        (P ((n : ℤ) + m - 2 - 2 * j.val) * P ((n : ℤ) + m - 2 * j.val)) /
          (P ((n : ℤ) - m - 2 - 2 * j.val) * P ((n : ℤ) - m - 2 * j.val)) := by
    intro j
    let hj : ℕ → ℂ := fun k ↦ P ((n : ℤ) - m - 2 * j.val + 2 * k - 2)
    have hfac : ∀ k : Fin m,
        baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot Λ₂ m k) 1 =
          hj (k.val + 2) / hj k.val := by
      intro k
      rw [baeRatio_def, takahashiStringRoot_def, takahashiStringRoot_def]
      dsimp [hj, P, x]
      congr 1 <;> push_cast <;> ring
    have hne : ∀ k : ℕ, k ≤ m → hj k ≠ 0 := by
      intro k hk
      exact hden _ (by omega) (by omega)
    simp_rw [hfac]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ hj (k + 2) / hj k) m, prod_div_add_two_range hm hne]
    have hjm : hj m = P ((n : ℤ) + m - 2 - 2 * j.val) := by
      dsimp [hj]; congr 1; ring
    have hjm1 : hj (m + 1) = P ((n : ℤ) + m - 2 * j.val) := by
      dsimp [hj]; congr 1; ring
    have hj0 : hj 0 = P ((n : ℤ) - m - 2 - 2 * j.val) := by
      dsimp [hj]; congr 1; ring
    have hj1 : hj 1 = P ((n : ℤ) - m - 2 * j.val) := by
      dsimp [hj]; congr 1; ring
    rw [hjm, hjm1, hj0, hj1]
  simp_rw [hinner]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦
      (P ((n : ℤ) + m - 2 - 2 * j) * P ((n : ℤ) + m - 2 * j)) /
        (P ((n : ℤ) - m - 2 - 2 * j) * P ((n : ℤ) - m - 2 * j))) n]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  let a : ℕ := m - n
  have ha_add : m = n + a := by omega
  have hnum1 : (∏ j ∈ Finset.range n, P ((n : ℤ) + m - 2 - 2 * j)) =
      ∏ i ∈ Finset.range n, P ((a + 2 * i : ℕ) : ℤ) := by
    rw [← Finset.prod_range_reflect (fun i ↦ P ((a + 2 * i : ℕ) : ℤ)) n]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    congr 1
    omega
  have hnum2 : (∏ j ∈ Finset.range n, P ((n : ℤ) + m - 2 * j)) =
      ∏ i ∈ Finset.range n, P ((a + 2 * (i + 1) : ℕ) : ℤ) := by
    rw [← Finset.prod_range_reflect (fun i ↦ P ((a + 2 * (i + 1) : ℕ) : ℤ)) n]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    congr 1
    omega
  have hden1 : (∏ j ∈ Finset.range n, P ((n : ℤ) - m - 2 - 2 * j)) =
      ∏ i ∈ Finset.range n, P (-((a + 2 * (i + 1) : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    omega
  have hden2 : (∏ j ∈ Finset.range n, P ((n : ℤ) - m - 2 * j)) =
      ∏ i ∈ Finset.range n, P (-((a + 2 * i : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    omega
  rw [hnum1, hnum2, hden1, hden2]
  have hratio : ∀ r : ℕ, P (r : ℤ) / P (-(r : ℤ)) = baeRatio (x : ℂ) ((r : ℂ) / 2) := fun r ↦ by
    rw [baeRatio_def]
    dsimp [P]
    congr 1 <;> push_cast <;> ring
  have hsplit :
      ((∏ i ∈ Finset.range n, P ((a + 2 * i : ℕ) : ℤ)) *
          (∏ i ∈ Finset.range n, P ((a + 2 * (i + 1) : ℕ) : ℤ))) /
        ((∏ i ∈ Finset.range n, P (-((a + 2 * (i + 1) : ℕ) : ℤ))) *
          (∏ i ∈ Finset.range n, P (-((a + 2 * i : ℕ) : ℤ)))) =
        (∏ i ∈ Finset.range n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2)) *
          (∏ i ∈ Finset.range n, baeRatio (x : ℂ) (((a + 2 * (i + 1) : ℕ) : ℂ) / 2)) := by
    rw [mul_comm (∏ i ∈ Finset.range n, P (-((a + 2 * (i + 1) : ℕ) : ℤ))), ← div_mul_div_comm,
      ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    simp_rw [hratio]
  rw [hsplit]
  have hrange_left : ∀ F : ℕ → ℂ,
      (∏ i ∈ Finset.range n, F i) = F 0 * ∏ i ∈ Finset.Ico 1 n, F i := by
    intro F
    have hs : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hs, Finset.prod_insert (by simp)]
  have hrange_right : ∀ F : ℕ → ℂ,
      (∏ i ∈ Finset.range n, F (i + 1)) = (∏ i ∈ Finset.Ico 1 n, F i) * F n := by
    intro F
    have hshift : (∏ i ∈ Finset.range n, F (i + 1)) = ∏ i ∈ Finset.Ico 1 (n + 1), F i := by
      rw [← Finset.prod_Ico_add' F 0 n 1]
      simp [Nat.Ico_zero_eq_range]
    rw [hshift, Finset.prod_Ico_succ_top hn]
  rw [hrange_left (fun i ↦ baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2)),
    hrange_right (fun i ↦ baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2))]
  by_cases heq : n = m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    have ha0 : a = 0 := by omega
    have hP0 : (x : ℂ) ≠ 0 := by
      dsimp [x]
      simpa [P] using hden 0 (by omega) (by omega)
    have hb0 : baeRatio (x : ℂ) (((a + 2 * 0 : ℕ) : ℂ) / 2) = 1 := by
      rw [ha0, mul_zero, add_zero, Nat.cast_zero, zero_div, baeRatio_def, mul_zero, add_zero,
        sub_zero, div_self hP0]
    rw [hb0, one_mul, ha0]
    simp only [zero_add]
    have hsq :
        (∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((2 * i : ℕ) : ℂ) / 2)) *
          (∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((2 * i : ℕ) : ℂ) / 2)) =
        ∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((2 * i : ℕ) : ℂ) / 2) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by ring
    rw [← mul_assoc, hsq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    have ha_abs : Int.natAbs ((n : ℤ) - (m : ℤ)) = a := by omega
    have hmin : min n m = n := min_eq_left hnm
    have hsum : a + 2 * n = n + m := by omega
    rw [ha_abs, hmin, hsum, mul_zero, add_zero]
    have hsq :
        (∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2)) *
          (∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2)) =
        ∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by ring
    calc
      baeRatio (x : ℂ) ((a : ℂ) / 2) *
          (∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2)) *
          ((∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2)) *
            baeRatio (x : ℂ) (((n + m : ℕ) : ℂ) / 2))
        = baeRatio (x : ℂ) ((a : ℂ) / 2) *
            ((∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2)) *
              (∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2))) *
            baeRatio (x : ℂ) (((n + m : ℕ) : ℂ) / 2) := by ring
      _ = baeRatio (x : ℂ) ((a : ℂ) / 2) *
            (∏ i ∈ Finset.Ico 1 n, baeRatio (x : ℂ) (((a + 2 * i : ℕ) : ℂ) / 2) ^ 2) *
            baeRatio (x : ℂ) (((n + m : ℕ) : ℂ) / 2) := by rw [hsq]

/-- Telescoping factorization of the string-string scattering double product into the
`stringPhaseShift n m (Λ₁ - Λ₂)` rational factors, matching Eq. (S.24)/(S.25)
(`main.tex:597, 609`). -/
theorem prod_takahashiStringRoot_baeScatteringPair {Λ₁ Λ₂ : ℝ} {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hden : ∀ r : ℤ, -(n + m : ℤ) ≤ r → r ≤ (n + m : ℤ) →
      ((Λ₁ - Λ₂ : ℝ) : ℂ) + (Complex.I / 2) * (r : ℂ) ≠ 0) :
    (∏ j : Fin n, ∏ k : Fin m,
        baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot Λ₂ m k) 1) =
      if n = m then
        (∏ j ∈ Finset.Ico 1 n,
            baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((2 * j : ℕ) : ℂ) / 2) ^ 2) *
          baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((2 * n : ℕ) : ℂ) / 2)
      else
        let a := Int.natAbs ((n : ℤ) - (m : ℤ))
        baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) ((a : ℂ) / 2) *
          (∏ j ∈ Finset.Ico 1 (min n m),
            baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((a + 2 * j : ℕ) : ℂ) / 2) ^ 2) *
          baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((n + m : ℕ) : ℂ) / 2) := by
  by_cases hnm : n ≤ m
  · exact prod_takahashiStringRoot_baeScatteringPair_le hn hnm hden
  · have hmn : m ≤ n := le_of_not_ge hnm
    have hden' : ∀ r : ℤ, -(m + n : ℤ) ≤ r → r ≤ (m + n : ℤ) →
        ((Λ₁ - Λ₂ : ℝ) : ℂ) + (Complex.I / 2) * (r : ℂ) ≠ 0 := by
      intro r hr1 hr2
      exact hden r (by omega) (by omega)
    have hswap := prod_takahashiStringRoot_baeScatteringPair_le hm hmn hden'
    have hperm :
        (∏ j : Fin n, ∏ k : Fin m,
          baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot Λ₂ m k) 1) =
        ∏ k : Fin m, ∏ j : Fin n,
          baeRatio (takahashiStringRoot Λ₁ m k - takahashiStringRoot Λ₂ n j) 1 := by
      rw [Finset.prod_comm]
      have heq_idx : ∀ (k : Fin m) (j : Fin n),
          takahashiStringRoot Λ₁ n (Fin.rev j) - takahashiStringRoot Λ₂ m (Fin.rev k) =
            takahashiStringRoot Λ₁ m k - takahashiStringRoot Λ₂ n j := by
        intro k j
        rw [takahashiStringRoot_def, takahashiStringRoot_def, takahashiStringRoot_def,
          takahashiStringRoot_def]
        have hj : (((Fin.rev j).val : ℂ) + 1) = (n : ℂ) - (j.val : ℂ) := by
          have hjlt : j.val + 1 ≤ n := j.isLt
          rw [Fin.val_rev, Nat.cast_sub hjlt]
          push_cast; ring
        have hk : (((Fin.rev k).val : ℂ) + 1) = (m : ℂ) - (k.val : ℂ) := by
          have hklt : k.val + 1 ≤ m := k.isLt
          rw [Fin.val_rev, Nat.cast_sub hklt]
          push_cast; ring
        rw [hj, hk]
        ring
      have hrev_m :
          (∏ k : Fin m, ∏ j : Fin n,
            baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot Λ₂ m k) 1) =
          ∏ k : Fin m, ∏ j : Fin n,
            baeRatio (takahashiStringRoot Λ₁ n (Fin.rev j) -
              takahashiStringRoot Λ₂ m (Fin.rev k)) 1 := by
        rw [← Equiv.prod_comp Fin.revPerm (fun k ↦ ∏ j : Fin n,
          baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot Λ₂ m k) 1)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        exact (Equiv.prod_comp Fin.revPerm (fun j ↦
          baeRatio (takahashiStringRoot Λ₁ n j -
            takahashiStringRoot Λ₂ m (Fin.revPerm k)) 1)).symm
      rw [hrev_m]
      refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      rw [heq_idx k j]
    rw [hperm, hswap]
    have hne : m ≠ n := by omega
    have hne' : n ≠ m := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_right_iff.mpr (fun h ↦ absurd h hne')]
    have ha : Int.natAbs ((m : ℤ) - (n : ℤ)) = Int.natAbs ((n : ℤ) - (m : ℤ)) := by omega
    dsimp only
    rw [ha, min_comm m n, add_comm m n]

/-- Distinct real string centers automatically satisfy the nonvanishing denominator condition
for `prod_takahashiStringRoot_baeScatteringPair`. -/
theorem takahashiStringRoot_diff_den_ne_zero {Λ₁ Λ₂ : ℝ} (hΛ : Λ₁ ≠ Λ₂) (r : ℤ) :
    ((Λ₁ - Λ₂ : ℝ) : ℂ) + (Complex.I / 2) * (r : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.I_re, zero_div, Complex.intCast_re, zero_mul, Complex.div_ofNat_im,
    Complex.I_im, Complex.intCast_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
  exact hΛ (sub_eq_zero.mp hre)

/-- Exponential `stringPhaseShift` form of `prod_takahashiStringRoot_baeScatteringPair`. -/
theorem prod_takahashiStringRoot_baeScatteringPair_eq_exp {Λ₁ Λ₂ : ℝ} {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hden : ∀ r : ℤ, -(n + m : ℤ) ≤ r → r ≤ (n + m : ℤ) →
      ((Λ₁ - Λ₂ : ℝ) : ℂ) + (Complex.I / 2) * (r : ℂ) ≠ 0) :
    (∏ j : Fin n, ∏ k : Fin m,
        baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot Λ₂ m k) 1) =
      (if n = m then (-1 : ℂ) else 1) *
        Complex.exp (Complex.I * (stringPhaseShift n m (Λ₁ - Λ₂) : ℂ)) := by
  rw [prod_takahashiStringRoot_baeScatteringPair hn hm hden, stringPhaseShift_def]
  have hb : ∀ k : ℕ, 1 ≤ k →
      baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) ((k : ℂ) / 2) =
        -Complex.exp (Complex.I * (phaseShift (k : ℝ) (Λ₁ - Λ₂) : ℂ)) := by
    intro k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa only [Complex.ofReal_natCast] using baeRatio_real_eq_exp_phaseShift hk_ne (Λ₁ - Λ₂)
  split_ifs with heq
  · subst heq
    have hprod_eq :
        (∏ j ∈ Finset.Ico 1 n, baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((2 * j : ℕ) : ℂ) / 2) ^ 2) =
          Complex.exp (Complex.I *
            ((2 * ∑ j ∈ Finset.Ico 1 n, phaseShift (2 * (j : ℝ)) (Λ₁ - Λ₂) : ℝ) : ℂ)) := by
      have hterm : ∀ j ∈ Finset.Ico 1 n,
          baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((2 * j : ℕ) : ℂ) / 2) ^ 2 =
            Complex.exp (Complex.I * ((2 * phaseShift (2 * (j : ℝ)) (Λ₁ - Λ₂) : ℝ) : ℂ)) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        rw [hb (2 * j) (by omega)]
        push_cast
        rw [neg_sq, sq, ← Complex.exp_add]
        congr 1; ring
      rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum, ← Finset.mul_sum,
        ← Complex.ofReal_sum, ← Finset.mul_sum]
    have hn_eq : baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((2 * n : ℕ) : ℂ) / 2) =
        -Complex.exp (Complex.I * (phaseShift (2 * (n : ℝ)) (Λ₁ - Λ₂) : ℂ)) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hb (2 * n) (by omega)
    rw [hprod_eq, hn_eq, mul_neg, ← Complex.exp_add, neg_eq_neg_one_mul]
    congr 2
    push_cast
    ring
  · dsimp only
    let a : ℕ := Int.natAbs ((n : ℤ) - (m : ℤ))
    have ha_pos : 1 ≤ a := by dsimp [a]; omega
    have h1 : baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) ((a : ℂ) / 2) =
        -Complex.exp (Complex.I * (phaseShift (a : ℝ) (Λ₁ - Λ₂) : ℂ)) := hb a ha_pos
    have h2 : (∏ j ∈ Finset.Ico 1 (min n m),
          baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((a + 2 * j : ℕ) : ℂ) / 2) ^ 2) =
        Complex.exp (Complex.I *
          ((2 * ∑ j ∈ Finset.Ico 1 (min n m),
            phaseShift ((a + 2 * j : ℕ) : ℝ) (Λ₁ - Λ₂) : ℝ) : ℂ)) := by
      have hterm : ∀ j ∈ Finset.Ico 1 (min n m),
          baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((a + 2 * j : ℕ) : ℂ) / 2) ^ 2 =
            Complex.exp (Complex.I *
              ((2 * phaseShift ((a + 2 * j : ℕ) : ℝ) (Λ₁ - Λ₂) : ℝ) : ℂ)) := by
        intro j _
        rw [hb (a + 2 * j) (by omega), neg_sq, sq, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum, ← Finset.mul_sum,
        ← Complex.ofReal_sum, ← Finset.mul_sum]
    have h3 : baeRatio ((Λ₁ - Λ₂ : ℝ) : ℂ) (((n + m : ℕ) : ℂ) / 2) =
        -Complex.exp (Complex.I * (phaseShift ((n + m : ℕ) : ℝ) (Λ₁ - Λ₂) : ℂ)) :=
      hb (n + m) (by omega)
    rw [h1, h2, h3]
    calc
      (-Complex.exp (Complex.I * (phaseShift (a : ℝ) (Λ₁ - Λ₂) : ℂ))) *
            Complex.exp (Complex.I *
              ((2 * ∑ j ∈ Finset.Ico 1 (min n m),
                phaseShift ((a + 2 * j : ℕ) : ℝ) (Λ₁ - Λ₂) : ℝ) : ℂ)) *
            (-Complex.exp (Complex.I * (phaseShift ((n + m : ℕ) : ℝ) (Λ₁ - Λ₂) : ℂ)))
        = (Complex.exp (Complex.I * (phaseShift (a : ℝ) (Λ₁ - Λ₂) : ℂ)) *
              Complex.exp (Complex.I *
                ((2 * ∑ j ∈ Finset.Ico 1 (min n m),
                  phaseShift ((a + 2 * j : ℕ) : ℝ) (Λ₁ - Λ₂) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (phaseShift ((n + m : ℕ) : ℝ) (Λ₁ - Λ₂) : ℂ)) := by ring
      _ = 1 * Complex.exp (Complex.I *
            (((phaseShift (a : ℝ) (Λ₁ - Λ₂) +
              2 * ∑ j ∈ Finset.Ico 1 (min n m),
                phaseShift ((a + 2 * j : ℕ) : ℝ) (Λ₁ - Λ₂) +
              phaseShift ((n + m : ℕ) : ℝ) (Λ₁ - Λ₂)) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, one_mul]
          congr 1; push_cast; ring

/-- Full symmetric `baeScatteringPair` double product between two Takahashi strings `(Λ₁, n)` and
`(Λ₂, m)` with `Λ₁ ≠ Λ₂` and `Λ₁ + Λ₂ ≠ 0`, Eq. (S.24) (`main.tex:597`). -/
theorem prod_baeScatteringPair_takahashiStringRoot {Λ₁ Λ₂ : ℝ} {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hdiff : Λ₁ ≠ Λ₂) (hsum : Λ₁ + Λ₂ ≠ 0) :
    (∏ j : Fin n, ∏ k : Fin m,
        baeScatteringPair (takahashiStringRoot Λ₁ n j) (takahashiStringRoot Λ₂ m k)) =
      Complex.exp (Complex.I *
        ((stringPhaseShift n m (Λ₁ + Λ₂) + stringPhaseShift n m (Λ₁ - Λ₂) : ℝ) : ℂ)) := by
  simp_rw [baeScatteringPair_def, Finset.prod_mul_distrib]
  have hplus :
      (∏ j : Fin n, ∏ k : Fin m,
          baeRatio (takahashiStringRoot Λ₁ n j + takahashiStringRoot Λ₂ m k) 1) =
        (if n = m then (-1 : ℂ) else 1) *
          Complex.exp (Complex.I * (stringPhaseShift n m (Λ₁ + Λ₂) : ℂ)) := by
    have hrew :
        (∏ j : Fin n, ∏ k : Fin m,
          baeRatio (takahashiStringRoot Λ₁ n j + takahashiStringRoot Λ₂ m k) 1) =
        ∏ j : Fin n, ∏ k : Fin m,
          baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot (-Λ₂) m k) 1 := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Equiv.prod_comp Fin.revPerm (fun k ↦
        baeRatio (takahashiStringRoot Λ₁ n j - takahashiStringRoot (-Λ₂) m k) 1)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hneg : -takahashiStringRoot Λ₂ m k = takahashiStringRoot (-Λ₂) m (Fin.rev k) :=
        neg_takahashiStringRoot Λ₂ m k
      simp only [Fin.revPerm_apply]
      rw [sub_eq_add_neg, ← hneg, neg_neg]
    rw [hrew]
    have hden : ∀ r : ℤ, -(n + m : ℤ) ≤ r → r ≤ (n + m : ℤ) →
        ((Λ₁ - (-Λ₂) : ℝ) : ℂ) + (Complex.I / 2) * (r : ℂ) ≠ 0 := fun r _ _ ↦
      takahashiStringRoot_diff_den_ne_zero (fun h ↦ hsum (by linarith)) r
    have hres := prod_takahashiStringRoot_baeScatteringPair_eq_exp hn hm hden
    simpa only [sub_neg_eq_add] using hres
  have hminus := prod_takahashiStringRoot_baeScatteringPair_eq_exp hn hm
    fun r _ _ ↦ takahashiStringRoot_diff_den_ne_zero hdiff r
  rw [hplus, hminus]
  by_cases heq : n = m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    calc
      (-1 : ℂ) * Complex.exp (Complex.I * (stringPhaseShift n m (Λ₁ + Λ₂) : ℂ)) *
          ((-1 : ℂ) * Complex.exp (Complex.I * (stringPhaseShift n m (Λ₁ - Λ₂) : ℂ)))
        = Complex.exp (Complex.I * (stringPhaseShift n m (Λ₁ + Λ₂) : ℂ)) *
            Complex.exp (Complex.I * (stringPhaseShift n m (Λ₁ - Λ₂) : ℂ)) := by ring
      _ = Complex.exp (Complex.I *
            ((stringPhaseShift n m (Λ₁ + Λ₂) + stringPhaseShift n m (Λ₁ - Λ₂) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, one_mul, one_mul, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- Any single Takahashi `n`-string satisfies `SatisfiesStringHypothesis δ`. -/
theorem satisfiesStringHypothesis_takahashiStringRoot (δ Λ : ℝ) (n : ℕ) :
    SatisfiesStringHypothesis δ (takahashiStringRoot Λ n) := by
  rw [satisfiesStringHypothesis_iff]
  intro j
  exact Or.inl ⟨n, Λ, j, rfl⟩

/-- Consing a boundary string `boundaryString δ l` preserves `SatisfiesStringHypothesis δ`. -/
theorem satisfiesStringHypothesis_cons_boundaryString {M : ℕ} {δ : ℝ} {lam : Fin M → ℂ}
    (l : ℕ) (h : SatisfiesStringHypothesis δ lam) :
    SatisfiesStringHypothesis δ (Fin.cons (boundaryString δ l) lam) := by
  rw [satisfiesStringHypothesis_iff] at h ⊢
  intro α
  refine Fin.cases ?_ (fun j ↦ h j) α
  exact Or.inr ⟨l, by simp⟩

/-- Consing the fundamental boundary root `boundaryRoot δ` preserves `SatisfiesStringHypothesis δ`.
-/
theorem satisfiesStringHypothesis_cons_boundaryRoot {M : ℕ} {δ : ℝ} {lam : Fin M → ℂ}
    (h : SatisfiesStringHypothesis δ lam) :
    SatisfiesStringHypothesis δ (Fin.cons (boundaryRoot δ) lam) := by
  have hb0 : boundaryRoot δ = boundaryString δ 0 := by
    rw [boundaryString_def, Nat.cast_zero, mul_zero, add_zero]
  rw [hb0]
  exact satisfiesStringHypothesis_cons_boundaryString 0 h

/-- Concatenating two tuples satisfying `SatisfiesStringHypothesis δ` via `Fin.append` preserves
`SatisfiesStringHypothesis δ`. -/
theorem satisfiesStringHypothesis_append {M₁ M₂ : ℕ} {δ : ℝ} {lam₁ : Fin M₁ → ℂ}
    {lam₂ : Fin M₂ → ℂ} (h₁ : SatisfiesStringHypothesis δ lam₁)
    (h₂ : SatisfiesStringHypothesis δ lam₂) :
    SatisfiesStringHypothesis δ (Fin.append lam₁ lam₂) := by
  rw [satisfiesStringHypothesis_iff] at h₁ h₂ ⊢
  intro α
  refine Fin.addCases ?_ ?_ α
  · intro i
    simpa only [Fin.append_left] using h₁ i
  · intro j
    simpa only [Fin.append_right] using h₂ j

/-- Any tuple whose entries are Takahashi strings or boundary strings satisfies
`SatisfiesStringHypothesis δ`. -/
theorem satisfiesStringHypothesis_of_takStrings {M : ℕ} (δ : ℝ) (lam : Fin M → ℂ)
    (h : ∀ α : Fin M,
      (∃ (n : ℕ) (Λ : ℝ) (j : Fin n), lam α = takahashiStringRoot Λ n j) ∨
      (∃ l : ℕ, lam α = boundaryString δ l)) :
    SatisfiesStringHypothesis δ lam :=
  (satisfiesStringHypothesis_iff δ lam).mpr h

/-! ### Two-Hole Excitation Root-Density Formula (Eq. (S.10)) -/

/-- Fourier-space two-hole excitation root-density shift
`Δ\tilde{ρ}_{θ₁,θ₂}(ω) = -(1 / (2 cosh (ω / 2))) * (cos (ω θ₁) + cos (ω θ₂)) * exp (|ω| / 2)`,
Eq. (S.10) (`main.tex:463`). -/
def fourierTwoHoleShift (θ₁ θ₂ ω : ℝ) : ℝ :=
  -(1 / (2 * Real.cosh (ω / 2))) * (Real.cos (ω * θ₁) + Real.cos (ω * θ₂)) * Real.exp (|ω| / 2)

theorem fourierTwoHoleShift_def (θ₁ θ₂ ω : ℝ) :
    fourierTwoHoleShift θ₁ θ₂ ω =
      -(1 / (2 * Real.cosh (ω / 2))) * (Real.cos (ω * θ₁) + Real.cos (ω * θ₂)) *
        Real.exp (|ω| / 2) := by
  rfl

/-- Exact two-hole Fourier-space root-density integral equation:
`2 * (1 + exp (-|ω|)) * fourierTwoHoleShift θ₁ θ₂ ω = -2 * (cos (ω θ₁) + cos (ω θ₂))`. -/
theorem two_mul_fourierTwoHoleShift_eq (θ₁ θ₂ ω : ℝ) :
    2 * (1 + Real.exp (-|ω|)) * fourierTwoHoleShift θ₁ θ₂ ω =
      -2 * (Real.cos (ω * θ₁) + Real.cos (ω * θ₂)) := by
  rw [fourierTwoHoleShift_def]
  have hcosh : Real.cosh (ω / 2) = (Real.exp (|ω| / 2) + Real.exp (-|ω| / 2)) / 2 := by
    rw [← Real.cosh_abs (ω / 2), abs_div, abs_two, Real.cosh_eq, neg_div]
  have hexp1 : Real.exp (|ω| / 2) * Real.exp (-|ω| / 2) = 1 := by
    rw [← Real.exp_add, show |ω| / 2 + -|ω| / 2 = 0 by ring, Real.exp_zero]
  have hexp2 : Real.exp (-|ω| / 2) * Real.exp (-|ω| / 2) = Real.exp (-|ω|) := by
    rw [← Real.exp_add, show -|ω| / 2 + -|ω| / 2 = -|ω| by ring]
  have hexp3 : Real.exp (-|ω| / 2) * Real.exp (|ω| / 2) = 1 := by
    rw [mul_comm, hexp1]
  have hpref : (1 + Real.exp (-|ω|)) * (1 / (2 * Real.cosh (ω / 2))) = Real.exp (-|ω| / 2) := by
    have hpos : 0 < Real.cosh (ω / 2) := Real.cosh_pos _
    rw [mul_one_div, div_eq_iff (by positivity), hcosh]
    calc
      1 + Real.exp (-|ω|) = Real.exp (|ω| / 2) * Real.exp (-|ω| / 2) +
          Real.exp (-|ω| / 2) * Real.exp (-|ω| / 2) := by rw [hexp1, hexp2]
      _ = Real.exp (-|ω| / 2) * (2 * ((Real.exp (|ω| / 2) + Real.exp (-|ω| / 2)) / 2)) := by ring
  calc
    2 * (1 + Real.exp (-|ω|)) *
        (-(1 / (2 * Real.cosh (ω / 2))) * (Real.cos (ω * θ₁) + Real.cos (ω * θ₂)) *
          Real.exp (|ω| / 2))
      = -2 * ((1 + Real.exp (-|ω|)) * (1 / (2 * Real.cosh (ω / 2)))) * Real.exp (|ω| / 2) *
          (Real.cos (ω * θ₁) + Real.cos (ω * θ₂)) := by ring
    _ = -2 * (Real.exp (-|ω| / 2) * Real.exp (|ω| / 2)) *
          (Real.cos (ω * θ₁) + Real.cos (ω * θ₂)) := by rw [hpref]; ring
    _ = -2 * (Real.cos (ω * θ₁) + Real.cos (ω * θ₂)) := by rw [hexp3, mul_one]

/-- Zero-mode two-hole root-count drop: `fourierTwoHoleShift θ₁ θ₂ 0 = -1`. -/
theorem fourierTwoHoleShift_zero (θ₁ θ₂ : ℝ) :
    fourierTwoHoleShift θ₁ θ₂ 0 = -1 := by
  rw [fourierTwoHoleShift_def]
  simp only [zero_div, Real.cosh_zero, zero_mul, Real.cos_zero, abs_zero, Real.exp_zero]
  ring

/-- Dropping one Bethe root (`M ↦ M - 1` for two-hole excitation) raises `totalSpinZ` by `+1`. -/
theorem totalSpinZ_twoHole {N M : ℕ} (hM : 1 ≤ M) :
    totalSpinZ N (M - 1) = totalSpinZ N M + 1 := by
  rw [totalSpinZ_def, totalSpinZ_def, Nat.cast_sub hM, Nat.cast_one]
  ring

private lemma baeRatio_zero_eq_neg_one {a : ℂ} (ha : a ≠ 0) :
    baeRatio 0 a = -1 := by
  rw [baeRatio_def, zero_add, zero_sub]
  have hden : -(Complex.I * a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero ha)
  field_simp [hden]

private lemma baePair_zero_eq_one {a : ℂ} (h1 : a + Complex.I / 2 ≠ 0)
    (h2 : a - Complex.I / 2 ≠ 0) : baePair 0 a = 1 := by
  rw [baePair_def, baeRatio_def, baeRatio_def, zero_add, zero_sub]
  have hd1 : a - Complex.I * (1 / 2 : ℂ) ≠ 0 := by
    convert h2 using 1; ring
  have hd2 : -a - Complex.I * (1 / 2 : ℂ) ≠ 0 := by
    intro h
    apply h1
    calc
      a + Complex.I / 2 = -(-a - Complex.I * (1 / 2 : ℂ)) := by ring
      _ = 0 := by rw [h, neg_zero]
  have hprod : (a - Complex.I * (1 / 2 : ℂ)) * (-a - Complex.I * (1 / 2 : ℂ)) ≠ 0 :=
    mul_ne_zero hd1 hd2
  rw [div_mul_div_comm, div_eq_one_iff_eq hprod]
  ring

/-- Unconditional non-degenerate witness showing `SatisfiesChargeBAE`, `SatisfiesSpinBAE`,
`SatisfiesSpinBAETower2`, and `SatisfiesSpinBAETower3` hold on a multi-particle state
(`N = 2`, `M = 2`, `L = 1`, `b = 1`). -/
theorem satisfiesBAE_nonvacuity_witness :
    ∃ (N M : ℕ) (L b : ℝ) (d : ℂ) (k : Fin N → ℝ) (lam : Fin M → ℂ),
      2 ≤ N ∧ 2 ≤ M ∧ 0 < L ∧ b ≠ 0 ∧ d ≠ 0 ∧
        SatisfiesChargeBAE N M L (b : ℂ) k lam ∧
        SatisfiesSpinBAE N M (b : ℂ) d lam ∧
        SatisfiesSpinBAETower2 N M (b : ℂ) (3 / 4) lam ∧
        SatisfiesSpinBAETower3 N M (b : ℂ) (5 / 4) lam := by
  let d : ℂ := Complex.I * ((3 / 4 : ℝ) : ℂ)
  let k : Fin 2 → ℝ := fun _ ↦ 4 * Real.arctan 2
  let lam : Fin 2 → ℂ := fun _ ↦ 0
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨2, 2, 1, 1, d, k, lam, le_rfl, le_rfl, zero_lt_one, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · simp [d, Complex.I_ne_zero]
  · rw [satisfiesChargeBAE_iff]
    intro j
    have hp := baePair_real_eq_exp_phaseShift 1 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, add_zero, sub_zero,
      phaseShift_apply_ne one_ne_zero, div_one] at hp
    simp only [Fin.prod_univ_two, lam, Complex.ofReal_one]
    rw [hp, ← Complex.exp_add]
    congr 1
    dsimp [k]
    push_cast
    ring
  · have hb1 : baePair 0 (1 : ℂ) = 1 :=
      baePair_zero_eq_one (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    have hd1 : baePair 0 d = 1 :=
      baePair_zero_eq_one (by norm_num [d, Complex.ext_iff]) (by norm_num [d, Complex.ext_iff])
    have hsc : baeScatteringPair (0 : ℂ) 0 = 1 := by
      rw [baeScatteringPair_def, add_zero, sub_zero, baeRatio_zero_eq_neg_one one_ne_zero]
      ring
    rw [satisfiesSpinBAE_iff]
    intro α
    fin_cases α
    · simp only [lam, Fin.isValue, Complex.ofReal_one, hb1, one_pow, hd1, mul_one,
        Fin.reduceFinMk, he0, Finset.prod_singleton, hsc]
    · simp only [lam, Fin.isValue, Complex.ofReal_one, hb1, one_pow, hd1, mul_one,
        Fin.reduceFinMk, he1, Finset.prod_singleton, hsc]
  · have hb1 : baePair 0 (1 : ℂ) = 1 :=
      baePair_zero_eq_one (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    have hsc : baeScatteringPair (0 : ℂ) 0 = 1 := by
      rw [baeScatteringPair_def, add_zero, sub_zero, baeRatio_zero_eq_neg_one one_ne_zero]
      ring
    rw [satisfiesSpinBAETower2_iff]
    intro α
    fin_cases α
    · simp only [lam, Fin.isValue, Complex.ofReal_one, hb1, one_pow, mul_one,
        Fin.reduceFinMk, he0, Finset.prod_singleton, hsc]
      rw [baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff]),
        baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff])]
      ring
    · simp only [lam, Fin.isValue, Complex.ofReal_one, hb1, one_pow, mul_one,
        Fin.reduceFinMk, he1, Finset.prod_singleton, hsc]
      rw [baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff]),
        baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff])]
      ring
  · have hb1 : baePair 0 (1 : ℂ) = 1 :=
      baePair_zero_eq_one (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    have hsc : baeScatteringPair (0 : ℂ) 0 = 1 := by
      rw [baeScatteringPair_def, add_zero, sub_zero, baeRatio_zero_eq_neg_one one_ne_zero]
      ring
    rw [satisfiesSpinBAETower3_iff]
    intro α
    fin_cases α
    · simp only [lam, Fin.isValue, Complex.ofReal_one, hb1, one_pow, mul_one,
        Fin.reduceFinMk, he0, Finset.prod_singleton, hsc]
      rw [baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff]),
        baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff]),
        baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff])]
      ring
    · simp only [lam, Fin.isValue, Complex.ofReal_one, hb1, one_pow, mul_one,
        Fin.reduceFinMk, he1, Finset.prod_singleton, hsc]
      rw [baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff]),
        baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff]),
        baeRatio_zero_eq_neg_one (by norm_num [Complex.ext_iff])]
      ring

end Papers.arxiv_2508_19330

end
end
