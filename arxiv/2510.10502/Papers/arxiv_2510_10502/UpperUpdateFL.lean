module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.PassThroughFL

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floating-Point Subtraction-Free Upper Pass-Through and Elementary Upper Updates

This module formalizes the floating-point counterparts of the upper bidiagonal pass-through sweep
(`stepElemUpp2UpperFL`, `sweepUpperStepsFL`), diagonal pass-through step (`stepDiagBDFL`,
`stepElemUpp2DiagAndUpperFL`), and local $O(m)$ subtraction-free left elementary upper update
(`leftMulElemUppBDFL`) on condensed representations `BDRep n m ℝ` for Rong Huang and Jungong Xue
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.stepElemUpp2UpperFL`,
  `Papers.arxiv_2510_10502.sweepUpperStepsFL`: floating-point upper-factor pass-through steps
  with unit-normalization, positive scaling, and $O(\mu)$ compound-minor perturbation bounds.
* `Papers.arxiv_2510_10502.stepDiagBDFL`,
  `Papers.arxiv_2510_10502.stepElemUpp2DiagAndUpperFL`: floating-point diagonal and ascending
  upper pass-through steps.
* `Papers.arxiv_2510_10502.leftMulElemUppBDFL`: local $O(m)$ floating-point left update on
  `BDRep n m ℝ` by `elemUpp n p u v` preserving unit-normalization, nonnegativity, positive
  scaling, first-column structural invariants, and $O(m \mu)$ compound-minor accuracy.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{pt1}`, lines 420–456) and Section 4.3 (`\label{er1}`, line 853).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset
open FloatingPoint (flAdd flMul flAdd_def flMul_def)

noncomputable section

private lemma mul_zero_or_one_real {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma zero_le_of_zero_or_one {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a := by
  rcases ha with rfl | rfl; exacts [le_rfl, zero_le_one]

private def uppSlotBar {n m : ℕ} (B : BDRep n m ℝ) (l q : ℕ) : ℝ :=
  if hq : q + 1 - l < n ∧ q + 1 < m ∧ l ≤ q + 1 then B.gBar ⟨q + 1 - l, hq.1⟩ ⟨q + 1, hq.2.1⟩
  else 1

private def uppSlotOff {n m : ℕ} (B : BDRep n m ℝ) (l q : ℕ) : ℝ :=
  if hq : q + 1 - l < n ∧ q + 1 < m ∧ l ≤ q + 1 then B.g ⟨q + 1 - l, hq.1⟩ ⟨q + 1, hq.2.1⟩
  else 0

private lemma uppSlot_nonneg {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsNonneg) {l : ℕ} (hl : 1 ≤ l)
    (q : ℕ) : 0 ≤ uppSlotBar B l q ∧ 0 ≤ uppSlotOff B l q :=
  ⟨by dsimp [uppSlotBar]; split_ifs with hq
      exacts [hB.1 ⟨q + 1 - l, hq.1⟩ ⟨q + 1, hq.2.1⟩ (by
        change (q + 1 - l : ℕ) ≠ q + 1; have := hq.2.2; exact fun h ↦ by omega), zero_le_one],
   by dsimp [uppSlotOff]; split_ifs with hq; exacts [hB.2 _ _, le_rfl]⟩

/-! ### 1. Floating-point upper pass-through scalars, step, and sweep -/

section UpperPassThroughFL

private structure StepUpperScalarsFL where
  xb'₀ : ℝ
  x'₀ : ℝ
  xb'₁ : ℝ
  x'₁ : ℝ
  u'₁ : ℝ
  v'₁ : ℝ

private def mkStepUpperFL (w p₀ u₀ u₁ xb₀ xb₁ x₁ v₀ : ℝ) (ρ : RoundEnv) :
    StepUpperScalarsFL :=
  let xb'₁_val := flMulUnit u₁ xb₁ (ρ.pert 4)
  { xb'₀ := flMulUnit u₀ xb₀ (ρ.pert 3)
    x'₀ := if w ≠ 0 then w else if v₀ ≠ 0 then 1 else 0
    xb'₁ := if w ≠ 0 then xb'₁_val else if v₀ ≠ 0 then 0 else xb'₁_val
    x'₁ := if w ≠ 0 then flDiv (flMul (flMul u₁ x₁ (ρ.pert 5)) p₀ (ρ.pert 6)) w (ρ.pert 7)
           else flMul u₁ x₁ (ρ.pert 5)
    u'₁ := if w ≠ 0 then 1 else if v₀ ≠ 0 then 0 else 1
    v'₁ := if w ≠ 0 then flDiv (flMul v₀ x₁ (ρ.pert 8)) w (ρ.pert 9)
           else if v₀ ≠ 0 then flMul v₀ x₁ (ρ.pert 8) else 0 }

private def calcStepUpperFL (u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : ℝ) (ρ : RoundEnv) :
    StepUpperScalarsFL :=
  let p₀ := flMul u₀ x₀ (ρ.pert 0)
  let p₁ := flMul v₀ xb₁ (ρ.pert 1)
  let w := flAdd p₀ p₁ (ρ.pert 2)
  mkStepUpperFL w p₀ u₀ u₁ xb₀ xb₁ x₁ v₀ ρ

private lemma calcStepUpperFL_unit {u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : ℝ}
    (hu₀ : u₀ = 0 ∨ u₀ = 1) (hu₁ : u₁ = 0 ∨ u₁ = 1)
    (hxb₀ : xb₀ = 0 ∨ xb₀ = 1) (hxb₁ : xb₁ = 0 ∨ xb₁ = 1) (ρ : RoundEnv) :
    let s := calcStepUpperFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ ρ
    (s.xb'₀ = 0 ∨ s.xb'₀ = 1) ∧ (s.xb'₁ = 0 ∨ s.xb'₁ = 1) ∧ (s.u'₁ = 0 ∨ s.u'₁ = 1) := by
  classical dsimp [calcStepUpperFL, mkStepUpperFL]
  rw [flMulUnit_of_unit hu₀ hxb₀, flMulUnit_of_unit hu₁ hxb₁]
  refine ⟨mul_zero_or_one_real hu₀ hxb₀, ?_, by split_ifs <;> simp⟩
  split_ifs
  exacts [mul_zero_or_one_real hu₁ hxb₁, Or.inl rfl, mul_zero_or_one_real hu₁ hxb₁]

private lemma calcStepUpperFL_zero_eqns {u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hu₁ : 0 ≤ u₁)
    (hxb₀ : 0 ≤ xb₀) (hx₀ : 0 ≤ x₀) (hxb₁ : 0 ≤ xb₁) (hx₁ : 0 ≤ x₁) :
    let s := calcStepUpperFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ RoundEnv.zero
    0 ≤ s.xb'₀ ∧ 0 ≤ s.x'₀ ∧ 0 ≤ s.xb'₁ ∧ 0 ≤ s.x'₁ ∧ 0 ≤ s.u'₁ ∧ 0 ≤ s.v'₁ ∧
      (xb₁ = 1 → x₁ = 0 → u₁ = 1 → s.xb'₁ = 1 ∧ s.x'₁ = 0 ∧ s.u'₁ = 1) ∧
      s.xb'₀ = u₀ * xb₀ ∧ s.x'₀ * s.u'₁ = u₀ * x₀ + v₀ * xb₁ ∧ s.xb'₁ * s.u'₁ = u₁ * xb₁ ∧
      s.x'₀ * s.v'₁ = v₀ * x₁ ∧ s.xb'₁ * s.v'₁ + s.x'₁ = u₁ * x₁ := by
  classical dsimp [calcStepUpperFL, mkStepUpperFL]
  simp only [RoundEnv.zero_pert, flMul_zero_pert, flAdd_zero_pert, flMulUnit_zero_pert,
    flDiv_zero_pert]
  have hw0 : 0 ≤ u₀ * x₀ + v₀ * xb₁ := add_nonneg (mul_nonneg hu₀ hx₀) (mul_nonneg hv₀ hxb₁)
  by_cases hw : u₀ * x₀ + v₀ * xb₁ = 0
  · have hnot : ¬ (u₀ * x₀ + v₀ * xb₁ ≠ 0) := not_not.mpr hw
    have hx : u₀ * x₀ = 0 := by linarith [mul_nonneg hu₀ hx₀, mul_nonneg hv₀ hxb₁]
    have hvxb : v₀ * xb₁ = 0 := by linarith [mul_nonneg hu₀ hx₀, mul_nonneg hv₀ hxb₁]
    simp only [hnot, ↓reduceIte]
    by_cases hv : v₀ = 0
    · simp only [hv, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      exact ⟨mul_nonneg hu₀ hxb₀, le_rfl, mul_nonneg hu₁ hxb₁, mul_nonneg hu₁ hx₁, zero_le_one,
        le_rfl, by rintro rfl rfl rfl; simp, trivial, hx.symm, mul_one _, trivial, trivial⟩
    · have hxb1_0 : xb₁ = 0 := (mul_eq_zero.mp hvxb).resolve_left hv
      simp only [hv, hxb1_0, not_false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      exact ⟨mul_nonneg hu₀ hxb₀, zero_le_one, le_rfl, mul_nonneg hu₁ hx₁, le_rfl,
        mul_nonneg hv₀ hx₁, fun h1 _ _ ↦ absurd h1 zero_ne_one, trivial, hx.symm, trivial,
        one_mul _, trivial⟩
  · simp only [hw, not_false_eq_true, ↓reduceIte]
    refine ⟨mul_nonneg hu₀ hxb₀, hw0, mul_nonneg hu₁ hxb₁,
      div_nonneg (mul_nonneg (mul_nonneg hu₁ hx₁) (mul_nonneg hu₀ hx₀)) hw0, zero_le_one,
      div_nonneg (mul_nonneg hv₀ hx₁) hw0, by rintro rfl rfl rfl; simp, trivial, mul_one _,
      mul_one _, mul_div_cancel₀ _ hw,
      (by ring : _ = u₁ * x₁ * (u₀ * x₀ + v₀ * xb₁) / (u₀ * x₀ + v₀ * xb₁)).trans
        (mul_div_cancel_right₀ _ hw)⟩

private lemma calcStepUpperFL_posScale {μ : ℝ} {ρ : RoundEnv} (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ u₀' v₀' u₁' xb₀' x₀' xb₁' x₁' : ℝ}
    (hv₀ : 0 ≤ v₀) (hx₀ : 0 ≤ x₀)
    (hu₀_u : u₀ = 0 ∨ u₀ = 1) (hu₁_u : u₁ = 0 ∨ u₁ = 1)
    (hxb₀_u : xb₀ = 0 ∨ xb₀ = 1) (hxb₁_u : xb₁ = 0 ∨ xb₁ = 1)
    (hu₀_eq : u₀' = u₀) (hu₁_eq : u₁' = u₁) (hxb₀_eq : xb₀' = xb₀) (hxb₁_eq : xb₁' = xb₁)
    (hpv₀ : PosScale v₀ v₀') (hpx₀ : PosScale x₀ x₀') (hpx₁ : PosScale x₁ x₁') :
    let s := calcStepUpperFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ RoundEnv.zero
    let s' := calcStepUpperFL u₀' v₀' u₁' xb₀' x₀' xb₁' x₁' ρ
    s'.xb'₀ = s.xb'₀ ∧ s'.xb'₁ = s.xb'₁ ∧ s'.u'₁ = s.u'₁ ∧
      PosScale s.x'₀ s'.x'₀ ∧ PosScale s.x'₁ s'.x'₁ ∧ PosScale s.v'₁ s'.v'₁ := by
  classical subst hu₀_eq hu₁_eq hxb₀_eq hxb₁_eq
  have hu₀ : 0 ≤ u₀' := zero_le_of_zero_or_one hu₀_u
  have hxb₁ : 0 ≤ xb₁' := zero_le_of_zero_or_one hxb₁_u
  have hp₀ := (PosScale.refl u₀').flMul hpx₀ (hρ.apply 0) hμ1
  have hp₁ := hpv₀.flMul (PosScale.refl xb₁') (hρ.apply 1) hμ1
  have hw := PosScale.flAdd (mul_nonneg hu₀ hx₀) (mul_nonneg hv₀ hxb₁) hp₀ hp₁ (hρ.apply 2) hμ1
  have hux₁ := (PosScale.refl u₁').flMul hpx₁ (hρ.apply 5) hμ1
  have hvx₁ := hpv₀.flMul hpx₁ (hρ.apply 8) hμ1
  dsimp only [calcStepUpperFL, mkStepUpperFL]
  simp only [RoundEnv.zero_pert, flMul_zero_pert, flAdd_zero_pert, flDiv_zero_pert,
    flMulUnit_of_unit hu₀_u hxb₀_u, flMulUnit_of_unit hu₁_u hxb₁_u]
  refine ⟨trivial, ite2_eq_of_iff hw.ne_zero_iff hpv₀.ne_zero_iff (u₁' * xb₁') 0 (u₁' * xb₁'),
    ite2_eq_of_iff hw.ne_zero_iff hpv₀.ne_zero_iff 1 0 1,
    PosScale.ite hw.ne_zero_iff hw (PosScale.ite hpv₀.ne_zero_iff (.refl 1) (.refl 0)),
    PosScale.ite hw.ne_zero_iff ((hux₁.flMul hp₀ (hρ.apply 6) hμ1).flDiv hw (hρ.apply 7) hμ1) hux₁,
    PosScale.ite hw.ne_zero_iff (hvx₁.flDiv hw (hρ.apply 9) hμ1)
      (PosScale.ite hpv₀.ne_zero_iff hvx₁ (.refl 0))⟩

private lemma calcStepUpperFL_pert {μ : ℝ} {ρ : RoundEnv} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hρ : ρ.BoundedBy μ) (u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : ℝ) :
    let uT := u₀ * (1 + ρ.pert 0); let vT := v₀ * (1 + ρ.pert 1)
    let sT := calcStepUpperFL uT vT u₁ xb₀ x₀ xb₁ x₁ RoundEnv.zero
    let sH := calcStepUpperFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ ρ
    RelApprox 1 μ u₀ uT ∧ RelApprox 1 μ v₀ vT ∧ RelApprox 2 μ sT.xb'₀ sH.xb'₀ ∧
      RelApprox 1 μ sT.x'₀ sH.x'₀ ∧ RelApprox 1 μ sT.xb'₁ sH.xb'₁ ∧
      RelApprox 4 μ sT.x'₁ sH.x'₁ ∧ sH.u'₁ = sT.u'₁ ∧ RelApprox 4 μ sT.v'₁ sH.v'₁ := by
  classical intro uT vT sT sH
  have huT : RelApprox 1 μ u₀ uT := relApprox_one_round hμ0 hμ1 (hρ.apply 0)
  have hvT : RelApprox 1 μ v₀ vT := relApprox_one_round hμ0 hμ1 (hρ.apply 1)
  let p₀ := flMul u₀ x₀ (ρ.pert 0); let p₁ := flMul v₀ xb₁ (ρ.pert 1)
  have hp₀ : uT * x₀ = p₀ := by dsimp [uT, p₀]; rw [flMul_def]; ring
  have hp₁ : vT * xb₁ = p₁ := by dsimp [vT, p₁]; rw [flMul_def]; ring
  let wT := p₀ + p₁; let wH := flAdd p₀ p₁ (ρ.pert 2)
  have hw_rel : RelApprox 1 μ wT wH := by
    dsimp [wT, wH]; rw [flAdd_def]; exact relApprox_one_round hμ0 hμ1 (hρ.apply 2)
  have hw_iff : wH ≠ 0 ↔ wT ≠ 0 := not_congr (relApprox_eq_zero_iff hμ1 hw_rel)
  have hv_iff : v₀ ≠ 0 ↔ vT ≠ 0 := (not_congr (relApprox_eq_zero_iff hμ1 hvT)).symm
  have hxb0_T : RelApprox 1 μ (u₀ * xb₀) (uT * xb₀) := by
    rw [show uT * xb₀ = (u₀ * xb₀) * (1 + ρ.pert 0) by dsimp [uT]; ring]
    exact relApprox_one_round hμ0 hμ1 (hρ.apply 0)
  have hxb0_rel := relApprox_trans hμ1 (relApprox_symm hμ1 hxb0_T)
    (relApprox_flMulUnit hμ0 hμ1 (hρ.apply 3))
  have hxb1_rel : RelApprox 1 μ (u₁ * xb₁) (flMulUnit u₁ xb₁ (ρ.pert 4)) :=
    relApprox_flMulUnit hμ0 hμ1 (hρ.apply 4)
  have hux1_rel : RelApprox 1 μ (u₁ * x₁) (flMul u₁ x₁ (ρ.pert 5)) := by
    rw [flMul_def]; exact relApprox_one_round hμ0 hμ1 (hρ.apply 5)
  have hvx1_rel : RelApprox 2 μ (vT * x₁) (flMul v₀ x₁ (ρ.pert 8)) := by
    have h1 : RelApprox 1 μ (vT * x₁) (v₀ * x₁) := by
      simpa using relApprox_mul hμ1 (relApprox_symm hμ1 hvT) (relApprox_refl μ x₁)
    rw [flMul_def]; exact relApprox_trans hμ1 h1 (relApprox_one_round hμ0 hμ1 (hρ.apply 8))
  have hsT : sT = mkStepUpperFL wT p₀ uT u₁ xb₀ xb₁ x₁ vT RoundEnv.zero := by
    dsimp [sT, calcStepUpperFL, wT]; simp [hp₀, hp₁]
  rw [hsT]; dsimp only [sH, calcStepUpperFL, mkStepUpperFL]
  simp only [RoundEnv.zero_pert, flMul_zero_pert, flMulUnit_zero_pert, flDiv_zero_pert]
  refine ⟨huT, hvT, hxb0_rel, relApprox_ite hw_iff hw_rel
      (relApprox_ite hv_iff (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 1))
        (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 0))),
    relApprox_ite hw_iff hxb1_rel
      (relApprox_ite hv_iff (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 0)) hxb1_rel),
    relApprox_ite hw_iff ?_ (relApprox_mono (by omega : 1 ≤ 4) hμ0 hμ1 hux1_rel),
    ite2_eq_of_iff hw_iff hv_iff 1 0 1,
    relApprox_ite hw_iff ?_ (relApprox_ite hv_iff
      (relApprox_mono (by omega : 2 ≤ 4) hμ0 hμ1 hvx1_rel)
      (relApprox_mono (Nat.zero_le 4) hμ0 hμ1 (relApprox_refl μ 0)))⟩
  · rw [flDiv_def, flMul_def]
    have hnum : RelApprox 2 μ (u₁ * x₁ * p₀) (flMul u₁ x₁ (ρ.pert 5) * p₀ * (1 + ρ.pert 6)) := by
      simpa using relApprox_trans hμ1 (relApprox_mul hμ1 hux1_rel (relApprox_refl μ p₀))
        (relApprox_one_round hμ0 hμ1 (hρ.apply 6))
    exact relApprox_trans hμ1 (relApprox_div hμ1 hnum hw_rel)
      (relApprox_one_round hμ0 hμ1 (hρ.apply 7))
  · rw [flDiv_def]
    exact relApprox_trans hμ1 (relApprox_div hμ1 hvx1_rel hw_rel)
      (relApprox_one_round hμ0 hμ1 (hρ.apply 9))

/-- Floating-point pass-through step commuting `elemUpp2 m (p + l - 1) u₀ v₀ u₁` rightward
past `B.upperFactor l`. -/
def stepElemUpp2UpperFL {n m : ℕ} (p l : ℕ) (st : ℝ × ℝ × ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) : BDRep n m ℝ × (ℝ × ℝ × ℝ) :=
  let q := p + l - 1
  let s := calcStepUpperFL st.1 st.2.1 st.2.2
    (uppSlotBar B l q) (uppSlotOff B l q)
    (uppSlotBar B l (q + 1)) (uppSlotOff B l (q + 1)) ρ
  ({ gBar := of fun (i : Fin n) (j : Fin m) ↦
       if (j : ℕ) = (i : ℕ) + l then
         if (j : ℕ) = q + 1 then s.xb'₀ else if (j : ℕ) = q + 2 then s.xb'₁ else B.gBar i j
       else B.gBar i j
     g := of fun (i : Fin n) (j : Fin m) ↦
       if (j : ℕ) = (i : ℕ) + l then
         if (j : ℕ) = q + 1 then s.x'₀ else if (j : ℕ) = q + 2 then s.x'₁ else B.g i j
       else B.g i j }, (s.u'₁, s.v'₁, 1))

private lemma stepElemUpp2UpperFL_factors_eq {n m : ℕ} (p : ℕ) {l : ℕ} (hl1 : 1 ≤ l)
    (st : ℝ × ℝ × ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    let res := stepElemUpp2UpperFL p l st B ρ
    (∀ k, 1 ≤ k → res.1.lowerFactor k = B.lowerFactor k) ∧ res.1.diagFactor = B.diagFactor ∧
      (∀ l', 1 ≤ l' → l' ≠ l → res.1.upperFactor l' = B.upperFactor l') :=
  ⟨fun k hk1 ↦ lowerFactor_congr_band hk1
      (fun i j _ ↦ by dsimp [stepElemUpp2UpperFL]; exact ite_eq_right (by omega))
      (fun i j _ ↦ by dsimp [stepElemUpp2UpperFL]; exact ite_eq_right (by omega)),
    diagFactor_congr_band fun i j hij ↦ by
      dsimp [stepElemUpp2UpperFL]; exact ite_eq_right (by omega),
    fun l' hl1' _ ↦ upperFactor_congr_band hl1'
      (fun i j _ ↦ by dsimp [stepElemUpp2UpperFL]; exact ite_eq_right (by omega))
      (fun i j _ ↦ by dsimp [stepElemUpp2UpperFL]; exact ite_eq_right (by omega))⟩

lemma stepElemUpp2UpperFL_unit {n m p l : ℕ} (hl1 : 1 ≤ l) {st : ℝ × ℝ × ℝ} {B : BDRep n m ℝ}
    (hu0 : st.1 = 0 ∨ st.1 = 1) (hu1 : st.2.2 = 0 ∨ st.2.2 = 1) (hB : B.IsUnitNormalized)
    (ρ : RoundEnv) :
    let res := stepElemUpp2UpperFL p l st B ρ
    res.1.IsUnitNormalized ∧ (res.2.1 = 0 ∨ res.2.1 = 1) ∧ res.2.2.2 = 1 := by
  let q := p + l - 1
  have hxb_u : ∀ r, uppSlotBar B l r = 0 ∨ uppSlotBar B l r = 1 := fun r ↦ by
    dsimp [uppSlotBar]; split_ifs; exacts [hB _ _ (by dsimp; omega), Or.inr rfl]
  obtain ⟨hub0, hub1, hu1'⟩ := calcStepUpperFL_unit hu0 hu1 (hxb_u q) (hxb_u (q + 1)) ρ
  refine ⟨fun i j hij ↦ ?_, hu1', rfl⟩
  dsimp [stepElemUpp2UpperFL]; split_ifs; exacts [hub0, hub1, hB i j hij, hB i j hij]

lemma stepElemUpp2UpperFL_zero_eq {n m p l : ℕ} (hp1 : p + 1 < n) (hl1 : 1 ≤ l) (hpl : p + l < m)
    (st : ℝ × ℝ × ℝ) {B : BDRep n m ℝ}
    (hu₀ : 0 ≤ st.1) (hv₀ : 0 ≤ st.2.1) (hu₁ : 0 ≤ st.2.2)
    (hlast : p + l + 1 = m → st.2.2 = 1) (hB : B.IsNonneg) :
    let q := p + l - 1
    let res := stepElemUpp2UpperFL p l st B RoundEnv.zero
    res.1.IsNonneg ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ res.2.2.2 = 1 ∧
      (p + l + 1 = m → res.2.1 = 1) ∧
      elemUpp2 m q st.1 st.2.1 st.2.2 * B.upperFactor l =
        res.1.upperFactor l * elemUpp2 m (q + 1) res.2.1 res.2.2.1 1 := by
  let q := p + l - 1
  set res := stepElemUpp2UpperFL p l st B RoundEnv.zero
  set s := calcStepUpperFL st.1 st.2.1 st.2.2
    (uppSlotBar B l q) (uppSlotOff B l q)
    (uppSlotBar B l (q + 1)) (uppSlotOff B l (q + 1)) RoundEnv.zero
  have hres_u1 : res.2.1 = s.u'₁ := rfl; have hres_v1 : res.2.2.1 = s.v'₁ := rfl
  have hgBar : ∀ (i : Fin n) (j : Fin m), res.1.gBar i j = if (j : ℕ) = (i : ℕ) + l then
      if (j : ℕ) = q + 1 then s.xb'₀ else if (j : ℕ) = q + 2 then s.xb'₁ else B.gBar i j
    else B.gBar i j := fun _ _ ↦ rfl
  have hg : ∀ (i : Fin n) (j : Fin m), res.1.g i j = if (j : ℕ) = (i : ℕ) + l then
      if (j : ℕ) = q + 1 then s.x'₀ else if (j : ℕ) = q + 2 then s.x'₁ else B.g i j
    else B.g i j := fun _ _ ↦ rfl
  obtain ⟨hxb0_nn, hx0_nn, hxb1_nn, hx1_nn, hu1_nn, hv1_nn, htail1,
    eq_pp, eq_pp1, eq_p1p1, eq_pp2, eq_p1p2⟩ := calcStepUpperFL_zero_eqns hu₀ hv₀ hu₁
      (uppSlot_nonneg hB hl1 q).1 (uppSlot_nonneg hB hl1 q).2
      (uppSlot_nonneg hB hl1 (q + 1)).1 (uppSlot_nonneg hB hl1 (q + 1)).2
  have h_end : p + l + 1 = m → s.xb'₁ = 1 ∧ s.x'₁ = 0 ∧ s.u'₁ = 1 := fun hm ↦ by
    have hnact : ¬ ((q + 1) + 1 - l < n ∧ (q + 1) + 1 < m ∧ l ≤ (q + 1) + 1) := by omega
    exact htail1 (by dsimp [uppSlotBar]; rw [dite_eq_right hnact])
      (by dsimp [uppSlotOff]; rw [dite_eq_right hnact]) (hlast hm)
  refine ⟨⟨fun i j hij ↦ by
      rw [hgBar]; split_ifs; exacts [hxb0_nn, hxb1_nn, hB.1 i j hij, hB.1 i j hij],
    fun i j ↦ by rw [hg]; split_ifs; exacts [hx0_nn, hx1_nn, hB.2 i j, hB.2 i j]⟩,
    hres_u1 ▸ hu1_nn, hres_v1 ▸ hv1_nn, rfl, fun hm ↦ hres_u1 ▸ (h_end hm).2.2, ?_⟩
  let xbOut : ℕ → ℝ := fun r ↦
    if r = q then s.xb'₀ else if r = q + 1 then s.xb'₁ else uppSlotBar B l r
  let xOut : ℕ → ℝ := fun r ↦
    if r = q then s.x'₀ else if r = q + 1 then s.x'₁ else uppSlotOff B l r
  have hUf : res.1.upperFactor l = biupp m 0 m xbOut xOut := by
    rw [res.1.upperFactor_eq_biupp_zero hl1]
    refine biupp_congr_active (fun r hr ↦ ?_) (fun r hr1 ↦ ?_)
    · rw [ite_eq_left ⟨Nat.zero_le _, hr⟩, ite_eq_left ⟨Nat.zero_le _, hr⟩]
      dsimp only [xbOut, uppSlotBar]; by_cases hrq : r = q
      · rw [ite_eq_left hrq, dite_eq_left ⟨by omega, by omega, by omega⟩, hgBar]
        rw [ite_eq_left (by dsimp; omega), ite_eq_left (by dsimp; omega)]
      · rw [ite_eq_right hrq]; by_cases hrq1 : r = q + 1
        · rw [ite_eq_left hrq1]; by_cases ha : r + 1 - l < n ∧ r + 1 < m ∧ l ≤ r + 1
          · rw [dite_eq_left ha, hgBar, ite_eq_left (by dsimp; omega),
              ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
          · rw [dite_eq_right ha]; exact (h_end (by omega)).1.symm
        · rw [ite_eq_right hrq1]; split_ifs with ha
          · rw [hgBar, ite_eq_left (by dsimp; omega), ite_eq_right (by dsimp; omega),
              ite_eq_right (by dsimp; omega)]
          · rfl
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
      dsimp only [xOut, uppSlotOff]; by_cases hrq : r = q
      · rw [ite_eq_left hrq, dite_eq_left ⟨by omega, by omega, by omega⟩, hg]
        rw [ite_eq_left (by dsimp; omega), ite_eq_left (by dsimp; omega)]
      · rw [ite_eq_right hrq]; by_cases hrq1 : r = q + 1
        · rw [ite_eq_left hrq1, dite_eq_left ⟨by omega, by omega, by omega⟩, hg]
          rw [ite_eq_left (by dsimp; omega), ite_eq_right (by dsimp; omega),
            ite_eq_left (by dsimp; omega)]
        · rw [ite_eq_right hrq1]; split_ifs with ha
          · rw [hg, ite_eq_left (by dsimp; omega), ite_eq_right (by dsimp; omega),
              ite_eq_right (by dsimp; omega)]
          · rfl
  rw [B.upperFactor_eq_biupp_zero hl1, hUf, hres_u1, hres_v1]
  change elemUpp2 m q st.1 st.2.1 st.2.2 * biupp m 0 m (uppSlotBar B l) (uppSlotOff B l) =
    biupp m 0 m xbOut xOut * elemUpp2 m (q + 1) s.u'₁ s.v'₁ 1
  ext i j; rw [elemUpp2_mul_apply (by omega)]; have := i.2; have := j.2
  by_cases hq2 : q + 2 < m
  · rw [mul_elemUpp2_apply hq2]; simp only [biupp_zero_self_apply]; dsimp only [xbOut, xOut]
    split_ifs <;> try (exfalso; omega)
    all_goals try simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
    all_goals (first
      | (rw [show (i : ℕ) = q by omega]; exact eq_pp.symm)
      | (rw [show (i : ℕ) = q by omega]; exact eq_pp1.symm)
      | exact eq_pp2.symm
      | (rw [show (i : ℕ) = q + 1 by omega]; exact eq_p1p1.symm)
      | (rw [show (i : ℕ) = q + 1 by omega]; exact eq_p1p2.symm))
  · obtain ⟨hxb1_1, _, hu1_1⟩ := h_end (by omega)
    rw [elemUpp2_one_right, hu1_1, elemUpp_one_of_succ_eq (by omega), Matrix.mul_one]
    have hbar1 : uppSlotBar B l (q + 1) = 1 := dite_eq_right (by omega)
    simp only [biupp_zero_self_apply]; dsimp only [xbOut, xOut]
    split_ifs <;> try (exfalso; omega)
    all_goals try simp only [mul_zero, add_zero]
    all_goals (first
      | (rw [show (i : ℕ) = q by omega]; exact eq_pp.symm)
      | (rw [show (i : ℕ) = q by omega, ← mul_one s.x'₀, ← hu1_1]; exact eq_pp1.symm)
      | (rw [show (i : ℕ) = q + 1 by omega]; simp [hxb1_1, hbar1, hlast (by omega)]))

lemma stepElemUpp2UpperFL_spec {n m p l : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (hp1 : p + 1 < n) (hl1 : 1 ≤ l) (hpl : p + l < m)
    {st₀ st : ℝ × ℝ × ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀_u : st₀.1 = 0 ∨ st₀.1 = 1) (hv₀0 : 0 ≤ st₀.2.1) (hu₁_u : st₀.2.2 = 0 ∨ st₀.2.2 = 1)
    (hlast : p + l + 1 = m → st₀.2.2 = 1)
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hps : BDRep.PosScaled B₀ B)
    (hstu₀ : st.1 = st₀.1) (hpsv₀ : PosScale st₀.2.1 st.2.1) (hstu₁ : st.2.2 = st₀.2.2) :
    let q := p + l - 1
    let res₀ := stepElemUpp2UpperFL p l st₀ B₀ RoundEnv.zero
    let res := stepElemUpp2UpperFL p l st B ρ
    (∀ k, 1 ≤ k → res.1.lowerFactor k = B.lowerFactor k) ∧ res.1.diagFactor = B.diagFactor ∧
      (∀ l', 1 ≤ l' → l' ≠ l → res.1.upperFactor l' = B.upperFactor l') ∧
      res₀.1.IsNonneg ∧ res₀.1.IsUnitNormalized ∧
      (res₀.2.1 = 0 ∨ res₀.2.1 = 1) ∧ 0 ≤ res₀.2.2.1 ∧ res₀.2.2.2 = 1 ∧
      (p + l + 1 = m → res₀.2.1 = 1) ∧
      BDRep.PosScaled res₀.1 res.1 ∧
      res.2.1 = res₀.2.1 ∧ PosScale res₀.2.2.1 res.2.2.1 ∧ res.2.2.2 = 1 ∧
      HasRelMinorPerturb (stepRelBound 30 μ)
        (elemUpp2 m q st.1 st.2.1 st.2.2 * B.upperFactor l)
        (res.1.upperFactor l * elemUpp2 m (q + 1) res.2.1 res.2.2.1 1) := by
  intro q res₀ res
  have hu₀0 : 0 ≤ st₀.1 := zero_le_of_zero_or_one hu₀_u
  have hu₁0 : 0 ≤ st₀.2.2 := zero_le_of_zero_or_one hu₁_u
  have hB : B.IsNonneg := hps.isNonneg hB₀
  have hu₀ : 0 ≤ st.1 := hstu₀ ▸ hu₀0
  have hv₀ : 0 ≤ st.2.1 := hpsv₀.nonneg hv₀0
  have hu₁ : 0 ≤ st.2.2 := hstu₁ ▸ hu₁0
  obtain ⟨hB0_nn, _, h0v, h0u2, h0end, _⟩ :=
    stepElemUpp2UpperFL_zero_eq hp1 hl1 hpl st₀ hu₀0 hv₀0 hu₁0 hlast hB₀
  obtain ⟨hB0_u, h0u1_u, _⟩ := stepElemUpp2UpperFL_unit hl1 hu₀_u hu₁_u hB₀_u RoundEnv.zero
  obtain ⟨huT_r, hvT_r, hxb0_r, hx0_r, hxb1_r, hx1_r, hu1_eq, hv1_r⟩ :=
    calcStepUpperFL_pert hμ0 hμ1 hρ st.1 st.2.1 st.2.2
      (uppSlotBar B l q) (uppSlotOff B l q) (uppSlotBar B l (q + 1)) (uppSlotOff B l (q + 1))
  let uT := st.1 * (1 + ρ.pert 0); let vT := st.2.1 * (1 + ρ.pert 1)
  set resT := stepElemUpp2UpperFL p l (uT, vT, st.2.2) B RoundEnv.zero
  obtain ⟨hBT_nn, hTu1, hTv1, hTu2, _, hBT_eq⟩ := stepElemUpp2UpperFL_zero_eq hp1 hl1 hpl
    (uT, vT, st.2.2) (relApprox_nonneg hμ1 hu₀ huT_r) (relApprox_nonneg hμ1 hv₀ hvT_r) hu₁
    (fun hm ↦ hstu₁ ▸ hlast hm) hB
  have hps' := (BDRep.posScaled_def B₀ B).mp hps
  have hbar_u : ∀ r, uppSlotBar B₀ l r = 0 ∨ uppSlotBar B₀ l r = 1 := fun r ↦ by
    dsimp [uppSlotBar]; split_ifs; exacts [hB₀_u _ _ (by dsimp; omega), Or.inr rfl]
  have hbar_eq : ∀ r, uppSlotBar B l r = uppSlotBar B₀ l r := fun r ↦ by
    dsimp [uppSlotBar]; split_ifs; exacts [hps'.1 _ _, rfl]
  have hoff_ps : ∀ r, PosScale (uppSlotOff B₀ l r) (uppSlotOff B l r) := fun r ↦ by
    dsimp [uppSlotOff]; split_ifs; exacts [hps'.2 _ _, .refl 0]
  obtain ⟨hps_xb0, hps_xb1, hps_u1, hps_x0, hps_x1, hps_v1⟩ :=
    calcStepUpperFL_posScale hμ1 hρ hv₀0 (uppSlot_nonneg hB₀ hl1 q).2
      hu₀_u hu₁_u (hbar_u q) (hbar_u (q + 1))
      hstu₀ hstu₁ (hbar_eq q) (hbar_eq (q + 1)) hpsv₀ (hoff_ps q) (hoff_ps (q + 1))
  obtain ⟨hLf, hDf, hUf_ne⟩ := stepElemUpp2UpperFL_factors_eq p hl1 st B ρ
  refine ⟨hLf, hDf, hUf_ne, hB0_nn, hB0_u, h0u1_u, h0v, h0u2, h0end,
    (BDRep.posScaled_def res₀.1 res.1).mpr ⟨fun i j ↦ by
        dsimp only [res, res₀, stepElemUpp2UpperFL]; simp only [Matrix.of_apply]; split_ifs
        exacts [hps_xb0, hps_xb1, hps'.1 i j, hps'.1 i j],
      fun i j ↦ by
        dsimp only [res, res₀, stepElemUpp2UpperFL]; simp only [Matrix.of_apply]; split_ifs
        exacts [hps_x0, hps_x1, hps'.2 i j, hps'.2 i j]⟩,
    hps_u1, hps_v1, rfl, ?_⟩
  have h_in := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (isTotallyNonnegRect_elemUpp2 m q hu₀ hv₀ hu₁) (upperFactor_isTotallyNonnegRect hB hl1)
    (hasRelMinorPerturb_elemUpp2 m q hμ0 hμ1 hu₀ hv₀ hu₁ huT_r hvT_r
      (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ st.2.2)))
    (refl_step μ (B.upperFactor l))
  rw [Nat.add_zero, hBT_eq] at h_in
  have hband : ∀ r (hp : r + 1 - l < n ∧ r + 1 < m ∧ l ≤ r + 1),
      (⟨r + 1, hp.2.1⟩ : Fin m).val = (⟨r + 1 - l, hp.1⟩ : Fin n).val + l := fun r hp ↦ by
    dsimp; have := hp.2.2; omega
  have hUf_pert : HasRelMinorPerturb (stepRelBound 8 μ)
      (resT.1.upperFactor l) (res.1.upperFactor l) := by
    rw [resT.1.upperFactor_eq_biupp_zero hl1, res.1.upperFactor_eq_biupp_zero hl1]
    refine (hasRelMinorPerturb_biupp_window m q (min m (q + 2)) (by omega)
      (Nat.min_le_left _ _) hμ0 hμ1 (k := 4)
      (uppSlotBar resT.1 l) (uppSlotOff resT.1 l) (uppSlotBar res.1 l) (uppSlotOff res.1 l)
      (fun r _ ↦ (uppSlot_nonneg hBT_nn hl1 r).1) (fun r _ ↦ (uppSlot_nonneg hBT_nn hl1 r).2)
      (fun r _ hout ↦ by
        dsimp [uppSlotBar]; split_ifs with hp <;> try rfl
        dsimp only [resT, res, stepElemUpp2UpperFL]; simp only [Matrix.of_apply]
        rw [ite_eq_left (hband r hp), ite_eq_left (hband r hp), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
      (fun r _ hout ↦ by
        dsimp [uppSlotOff]; split_ifs with hp <;> try rfl
        dsimp only [resT, res, stepElemUpp2UpperFL]; simp only [Matrix.of_apply]
        rw [ite_eq_left (hband r hp), ite_eq_left (hband r hp), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
      (fun r _ _ ↦ by
        dsimp [uppSlotBar]; split_ifs with hp
        · dsimp only [resT, res, stepElemUpp2UpperFL]; simp only [Matrix.of_apply]
          rw [ite_eq_left (hband r hp), ite_eq_left (hband r hp)]
          by_cases hrq : (⟨r + 1, hp.2.1⟩ : Fin m).val = q + 1
          · rw [ite_eq_left hrq, ite_eq_left hrq]; exact relApprox_mono (by omega) hμ0 hμ1 hxb0_r
          · rw [ite_eq_right hrq, ite_eq_right hrq,
              ite_eq_left (by dsimp at hrq ⊢; omega : (⟨r + 1, hp.2.1⟩ : Fin m).val = q + 2),
              ite_eq_left (by dsimp at hrq ⊢; omega : (⟨r + 1, hp.2.1⟩ : Fin m).val = q + 2)]
            exact relApprox_mono (by omega) hμ0 hμ1 hxb1_r
        · exact relApprox_mono (Nat.zero_le 4) hμ0 hμ1 (relApprox_refl μ 1))
      (fun r _ _ ↦ by
        dsimp [uppSlotOff]; split_ifs with hp
        · dsimp only [resT, res, stepElemUpp2UpperFL]; simp only [Matrix.of_apply]
          rw [ite_eq_left (hband r hp), ite_eq_left (hband r hp)]
          by_cases hrq : (⟨r + 1, hp.2.1⟩ : Fin m).val = q + 1
          · rw [ite_eq_left hrq, ite_eq_left hrq]; exact relApprox_mono (by omega) hμ0 hμ1 hx0_r
          · rw [ite_eq_right hrq, ite_eq_right hrq,
              ite_eq_left (by dsimp at hrq ⊢; omega : (⟨r + 1, hp.2.1⟩ : Fin m).val = q + 2),
              ite_eq_left (by dsimp at hrq ⊢; omega : (⟨r + 1, hp.2.1⟩ : Fin m).val = q + 2)]
            exact hx1_r
        · exact relApprox_mono (Nat.zero_le 4) hμ0 hμ1 (relApprox_refl μ 0))).mono
      (stepRelBound_mono_left (by omega) hμ0 hμ1)
  have hE_out : HasRelMinorPerturb (stepRelBound 8 μ)
      (elemUpp2 m (q + 1) resT.2.1 resT.2.2.1 1)
      (elemUpp2 m (q + 1) res.2.1 res.2.2.1 1) := by
    change HasRelMinorPerturb (stepRelBound (2 * 4) μ) _ _
    have hu1' : RelApprox 4 μ resT.2.1 res.2.1 := by
      dsimp only [resT, res, stepElemUpp2UpperFL, uT, vT]; rw [hu1_eq]
      exact relApprox_mono (Nat.zero_le 4) hμ0 hμ1 (relApprox_refl μ _)
    exact hasRelMinorPerturb_elemUpp2 m (q + 1) hμ0 hμ1 hTu1 hTv1 zero_le_one hu1'
      (by dsimp only [resT, res, stepElemUpp2UpperFL, uT, vT]; exact hv1_r)
      (relApprox_mono (Nat.zero_le 4) hμ0 hμ1 (relApprox_refl μ 1))
  exact (h_in.trans_stepRelBound hμ0 hμ1 (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (upperFactor_isTotallyNonnegRect hBT_nn hl1)
    (isTotallyNonnegRect_elemUpp2 m (q + 1) hTu1 hTv1 zero_le_one) hUf_pert hE_out)).mono
    (stepRelBound_mono_left (by omega) hμ0 hμ1)

/-- Floating-point sweep propagating `elemUpp2 m` rightward across ascending upper bidiagonal
factors `lStart` up to `lStart + d - 1`. -/
def sweepUpperStepsFL {n m : ℕ} (p lStart : ℕ) :
    ℕ → BDRep n m ℝ × (ℝ × ℝ × ℝ) → RoundEnv → BDRep n m ℝ × (ℝ × ℝ × ℝ)
  | 0, acc, _ => acc
  | d + 1, acc, ρ =>
    let mid := stepElemUpp2UpperFL p lStart acc.2 acc.1 (ρ.sub 0)
    sweepUpperStepsFL p (lStart + 1) d mid (ρ.sub 1)

lemma sweepUpperStepsFL_unit {n m : ℕ} (p : ℕ) :
    ∀ (lStart d : ℕ) (acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) (ρ : RoundEnv), 1 ≤ lStart →
      (acc.2.1 = 0 ∨ acc.2.1 = 1) → (acc.2.2.2 = 0 ∨ acc.2.2.2 = 1) →
      acc.1.IsUnitNormalized → (sweepUpperStepsFL p lStart d acc ρ).1.IsUnitNormalized
  | _, 0, _, _, _, _, _, h => h
  | lStart, d + 1, acc, ρ, hl1, hu0, hu1, h => by
    obtain ⟨hmu, hru0, hru2⟩ := stepElemUpp2UpperFL_unit hl1 hu0 hu1 h (ρ.sub 0)
    exact sweepUpperStepsFL_unit p (lStart + 1) d _ (ρ.sub 1) (by omega) hru0 (Or.inr hru2) hmu

lemma sweepUpperStepsFL_spec {n m p : ℕ} (hp1 : p + 1 < n) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∀ (lStart d : ℕ) (acc₀ acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) (ρ : RoundEnv),
      ρ.BoundedBy μ → 1 ≤ lStart → p + lStart + d ≤ m →
      (acc₀.2.1 = 0 ∨ acc₀.2.1 = 1) → 0 ≤ acc₀.2.2.1 → (acc₀.2.2.2 = 0 ∨ acc₀.2.2.2 = 1) →
      (p + lStart + 1 = m → acc₀.2.2.2 = 1) → acc₀.1.IsNonneg → acc₀.1.IsUnitNormalized →
      BDRep.PosScaled acc₀.1 acc.1 →
      acc.2.1 = acc₀.2.1 → PosScale acc₀.2.2.1 acc.2.2.1 → acc.2.2.2 = acc₀.2.2.2 →
      let res₀ := sweepUpperStepsFL p lStart d acc₀ RoundEnv.zero
      let res := sweepUpperStepsFL p lStart d acc ρ
      (∀ k, 1 ≤ k → res.1.lowerFactor k = acc.1.lowerFactor k) ∧
        res.1.diagFactor = acc.1.diagFactor ∧
        (∀ l', 1 ≤ l' → (l' < lStart ∨ lStart + d ≤ l') →
          res.1.upperFactor l' = acc.1.upperFactor l') ∧
        res₀.1.IsNonneg ∧ res₀.1.IsUnitNormalized ∧
        0 ≤ res₀.2.1 ∧ 0 ≤ res₀.2.2.1 ∧
        (0 < d → p + lStart + d = m → res₀.2.1 = 1) ∧
        BDRep.PosScaled res₀.1 res.1 ∧
        res.2.1 = res₀.2.1 ∧ PosScale res₀.2.2.1 res.2.2.1 ∧
        (0 < d → p + lStart + d = m → res.2.1 = 1) ∧
        HasRelMinorPerturb (stepRelBound (30 * d) μ)
          (elemUpp2 m (p + lStart - 1) acc.2.1 acc.2.2.1 acc.2.2.2 *
            rangeProdAsc lStart (lStart + d) acc.1.upperFactor)
          (rangeProdAsc lStart (lStart + d) res.1.upperFactor *
            elemUpp2 m (p + lStart + d - 1) res.2.1 res.2.2.1 (if d = 0 then acc.2.2.2 else 1))
  | _, 0, acc₀, acc, _, _, _, _, hu0_u, hv0_0, _, _, hB0, hB0_u, hps, hsu0, hsv0, _ =>
    ⟨fun _ _ ↦ rfl, rfl, fun _ _ _ ↦ rfl, hB0, hB0_u, zero_le_of_zero_or_one hu0_u, hv0_0,
      fun h _ ↦ by omega, hps, hsu0, hsv0, fun h _ ↦ by omega, by
      rw [sweepUpperStepsFL, Nat.mul_zero, Nat.add_zero, rangeProdAsc_of_le le_rfl,
        Matrix.mul_one, Matrix.one_mul, ite_eq_left rfl]
      exact refl_step μ _⟩
  | lStart, d + 1, acc₀, acc, ρ, hρ, hl1, hdm, hu0_u, hv0_0, hu1_u, hlast1,
      hB0, hB0_u, hps, hsu0, hsv0, hsu1 => by
    obtain ⟨hm_L, hm_D, hm_U, hm0_nn, hm0_u, hmu0_u, hmv0_0, hmu2_0, hm0_end,
      hm_ps, hms1, hms2, hms3, hm_pert⟩ :=
      stepElemUpp2UpperFL_spec hμ0 hμ1 (hρ.sub 0) hp1 hl1 (by omega)
        hu0_u hv0_0 hu1_u hlast1 hB0 hB0_u hps hsu0 hsv0 hsu1
    set mid₀ := stepElemUpp2UpperFL p lStart acc₀.2 acc₀.1 RoundEnv.zero
    set mid := stepElemUpp2UpperFL p lStart acc.2 acc.1 (ρ.sub 0)
    obtain ⟨hr_L, hr_D, hr_U, hr0_nn, hr0_u, hru0_0, hrv0_0, hr0_end,
      hr_ps, hrs1, hrs2, _, hr_pert⟩ :=
      sweepUpperStepsFL_spec hp1 hμ0 hμ1 (lStart + 1) d mid₀ mid (ρ.sub 1) (hρ.sub 1)
        (by omega) (by omega) hmu0_u hmv0_0 (Or.inr hmu2_0) (fun _ ↦ hmu2_0) hm0_nn hm0_u
        hm_ps hms1 hms2 (hms3.trans hmu2_0.symm)
    set fin₀ := sweepUpperStepsFL p (lStart + 1) d mid₀ RoundEnv.zero
    set fin := sweepUpperStepsFL p (lStart + 1) d mid (ρ.sub 1)
    have hfin0_end : 0 < d + 1 → p + lStart + (d + 1) = m → fin₀.2.1 = 1 := fun _ h ↦ by
      rcases eq_or_ne d 0 with rfl | _; exacts [hm0_end (by omega), hr0_end (by omega) (by omega)]
    dsimp only; simp only [sweepUpperStepsFL, RoundEnv.sub_zero]
    refine ⟨fun k hk1 ↦ (hr_L k hk1).trans (hm_L k hk1), hr_D.trans hm_D,
      fun l' hl1' _ ↦ (hr_U l' hl1' (by omega)).trans (hm_U l' hl1' (by omega)),
      hr0_nn, hr0_u, hru0_0, hrv0_0, hfin0_end, hr_ps, hrs1, hrs2,
      fun h1 h2 ↦ hrs1.trans (hfin0_end h1 h2), ?_⟩
    have hm_nn := hm_ps.isNonneg hm0_nn
    have hrest : rangeProdAsc (lStart + 1) (lStart + 1 + d) acc.1.upperFactor =
        rangeProdAsc (lStart + 1) (lStart + 1 + d) mid.1.upperFactor :=
      rangeProdAsc_congr fun l _ _ ↦ (hm_U l (by omega) (by omega)).symm
    have hcn_rest :
        (rangeProdAsc (lStart + 1) (lStart + 1 + d) mid.1.upperFactor).IsTotallyNonnegRect :=
      isTotallyNonnegRect_rangeProdAsc fun l _ _ ↦ upperFactor_isTotallyNonnegRect hm_nn (by omega)
    have h1 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
      ((isTotallyNonnegRect_elemUpp2 m (p + lStart - 1) (hsu0 ▸ zero_le_of_zero_or_one hu0_u)
        (hsv0.nonneg hv0_0) (hsu1 ▸ zero_le_of_zero_or_one hu1_u)).mul
        (upperFactor_isTotallyNonnegRect (hps.isNonneg hB0) hl1))
      hcn_rest hm_pert (refl_step μ _)
    rw [hms3, ite_self, show p + (lStart + 1) - 1 = p + lStart by omega] at hr_pert
    have h2 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
      (upperFactor_isTotallyNonnegRect hm_nn hl1)
      ((isTotallyNonnegRect_elemUpp2 m (p + lStart) (hms1 ▸ zero_le_of_zero_or_one hmu0_u)
        (hms2.nonneg hmv0_0) zero_le_one).mul hcn_rest)
      (refl_step μ (mid.1.upperFactor lStart)) hr_pert
    rw [Nat.add_zero, Matrix.mul_assoc (mid.1.upperFactor lStart),
      show p + lStart - 1 + 1 = p + lStart by omega] at h1
    rw [Nat.zero_add] at h2
    rw [show lStart + (d + 1) = lStart + 1 + d by omega,
      rangeProdAsc_succ_left (by omega : lStart < lStart + 1 + d),
      rangeProdAsc_succ_left (by omega : lStart < lStart + 1 + d),
      ← Matrix.mul_assoc (elemUpp2 m _ _ _ _), hrest,
      hr_U lStart hl1 (Or.inl (Nat.lt_succ_self lStart)),
      show p + lStart + (d + 1) - 1 = p + (lStart + 1) + d - 1 by omega,
      ite_eq_right (Nat.succ_ne_zero d), Matrix.mul_assoc (mid.1.upperFactor _),
      show 30 * (d + 1) = 30 + 30 * d by omega]
    exact h1.trans_stepRelBound hμ0 hμ1 h2

end UpperPassThroughFL

/-! ### 2. Floating-point diagonal and ascending upper pass-through -/

section DiagAndUpperPassThroughFL

private structure StepDiagScalarsFL where
  d'₀ : ℝ
  d'₁ : ℝ
  u''₀ : ℝ
  v''₀ : ℝ
  u''₁ : ℝ

private def calcStepDiagFL (m p : ℕ) (u₀ v₀ u₁ d₀ d₁ : ℝ) (ρ : RoundEnv) :
    StepDiagScalarsFL :=
  let p₀ := flMul d₀ u₀ (ρ.pert 0)
  let p₁ := flMul d₁ u₁ (ρ.pert 1)
  { d'₀ := if p₀ ≠ 0 then p₀ else 1
    d'₁ := if p + 2 = m then p₁ else if p₁ ≠ 0 then p₁ else 1
    u''₀ := if p₀ ≠ 0 then 1 else 0
    v''₀ := if p₀ ≠ 0 then flDiv (flMul d₁ v₀ (ρ.pert 2)) p₀ (ρ.pert 3)
            else flMul d₁ v₀ (ρ.pert 2)
    u''₁ := if p + 2 = m then 1 else if p₁ ≠ 0 then 1 else 0 }

private lemma calcStepDiagFL_unit (m p : ℕ) (u₀ v₀ u₁ d₀ d₁ : ℝ) (ρ : RoundEnv) :
    let s := calcStepDiagFL m p u₀ v₀ u₁ d₀ d₁ ρ
    (s.u''₀ = 0 ∨ s.u''₀ = 1) ∧ (s.u''₁ = 0 ∨ s.u''₁ = 1) := by
  dsimp [calcStepDiagFL]; exact ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩

private lemma calcStepDiagFL_zero_eqns (m p : ℕ) {u₀ v₀ u₁ d₀ d₁ : ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hu₁ : 0 ≤ u₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    let s := calcStepDiagFL m p u₀ v₀ u₁ d₀ d₁ RoundEnv.zero
    0 ≤ s.d'₀ ∧ 0 ≤ s.d'₁ ∧ 0 ≤ s.u''₀ ∧ 0 ≤ s.v''₀ ∧ 0 ≤ s.u''₁ ∧
      (p + 2 = m → s.u''₁ = 1) ∧ s.d'₀ * s.u''₀ = u₀ * d₀ ∧
      s.d'₀ * s.v''₀ = v₀ * d₁ ∧ s.d'₁ * s.u''₁ = u₁ * d₁ := by
  dsimp [calcStepDiagFL]
  simp only [RoundEnv.zero_pert, flMul_zero_pert, flDiv_zero_pert]
  have h0 : (0 ≤ if d₀ * u₀ ≠ 0 then d₀ * u₀ else (1 : ℝ)) ∧
      (0 ≤ if d₀ * u₀ ≠ 0 then (1 : ℝ) else 0) ∧
      (0 ≤ if d₀ * u₀ ≠ 0 then d₁ * v₀ / (d₀ * u₀) else d₁ * v₀) ∧
      (if d₀ * u₀ ≠ 0 then d₀ * u₀ else 1) * (if d₀ * u₀ ≠ 0 then 1 else 0) = u₀ * d₀ ∧
      (if d₀ * u₀ ≠ 0 then d₀ * u₀ else 1) *
        (if d₀ * u₀ ≠ 0 then d₁ * v₀ / (d₀ * u₀) else d₁ * v₀) = v₀ * d₁ := by
    by_cases hz : d₀ * u₀ = 0
    · have hnot : ¬ (d₀ * u₀ ≠ 0) := not_not.mpr hz
      have hu0d0 : u₀ * d₀ = 0 := by rw [mul_comm, hz]
      simp only [hnot, ↓reduceIte, hu0d0]
      exact ⟨zero_le_one, le_rfl, mul_nonneg hd₁ hv₀, one_mul 0, (one_mul _).trans (mul_comm _ _)⟩
    · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
      exact ⟨mul_nonneg hd₀ hu₀, zero_le_one,
        div_nonneg (mul_nonneg hd₁ hv₀) (mul_nonneg hd₀ hu₀), mul_comm _ _,
        (mul_div_cancel₀ _ hz).trans (mul_comm _ _)⟩
  have h1 : (0 ≤ if p + 2 = m then d₁ * u₁ else if d₁ * u₁ ≠ 0 then d₁ * u₁ else (1 : ℝ)) ∧
      (0 ≤ if p + 2 = m then (1 : ℝ) else if d₁ * u₁ ≠ 0 then 1 else 0) ∧
      (p + 2 = m → (if p + 2 = m then (1 : ℝ) else if d₁ * u₁ ≠ 0 then 1 else 0) = 1) ∧
      (if p + 2 = m then d₁ * u₁ else if d₁ * u₁ ≠ 0 then d₁ * u₁ else 1) *
        (if p + 2 = m then 1 else if d₁ * u₁ ≠ 0 then 1 else 0) = u₁ * d₁ := by
    by_cases hm2 : p + 2 = m
    · simp only [hm2, ↓reduceIte, mul_one]
      exact ⟨mul_nonneg hd₁ hu₁, zero_le_one, fun _ ↦ trivial, mul_comm _ _⟩
    · simp only [hm2, ↓reduceIte]; by_cases hz : d₁ * u₁ = 0
      · have hnot : ¬ (d₁ * u₁ ≠ 0) := not_not.mpr hz
        have hu1d1 : u₁ * d₁ = 0 := by rw [mul_comm, hz]
        simp only [hnot, ↓reduceIte, mul_zero, hu1d1]
        exact ⟨zero_le_one, le_rfl, False.elim, trivial⟩
      · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
        exact ⟨mul_nonneg hd₁ hu₁, zero_le_one, False.elim, mul_comm _ _⟩
  exact ⟨h0.1, h1.1, h0.2.1, h0.2.2.1, h1.2.1, h1.2.2.1, h0.2.2.2.1, h0.2.2.2.2, h1.2.2.2⟩

private lemma calcStepDiagFL_posScale {μ : ℝ} {ρ : RoundEnv} (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (m p : ℕ) {u₀ v₀ u₁ d₀ d₁ u₀' v₀' u₁' d₀' d₁' : ℝ}
    (hpu₀ : PosScale u₀ u₀') (hpv₀ : PosScale v₀ v₀') (hpu₁ : PosScale u₁ u₁')
    (hpd₀ : PosScale d₀ d₀') (hpd₁ : PosScale d₁ d₁') :
    let s := calcStepDiagFL m p u₀ v₀ u₁ d₀ d₁ RoundEnv.zero
    let s' := calcStepDiagFL m p u₀' v₀' u₁' d₀' d₁' ρ
    PosScale s.d'₀ s'.d'₀ ∧ PosScale s.d'₁ s'.d'₁ ∧ s'.u''₀ = s.u''₀ ∧
      PosScale s.v''₀ s'.v''₀ ∧ s'.u''₁ = s.u''₁ := by
  have hp₀ := hpd₀.flMul hpu₀ (hρ.apply 0) hμ1
  have hp₁ := hpd₁.flMul hpu₁ (hρ.apply 1) hμ1
  have hdv := hpd₁.flMul hpv₀ (hρ.apply 2) hμ1
  dsimp only [calcStepDiagFL]
  simp only [RoundEnv.zero_pert, flMul_zero_pert, flDiv_zero_pert]
  refine ⟨PosScale.ite hp₀.ne_zero_iff hp₀ (.refl 1),
    PosScale.ite Iff.rfl hp₁ (PosScale.ite hp₁.ne_zero_iff hp₁ (.refl 1)),
    by simp only [← hp₀.ne_zero_iff],
    PosScale.ite hp₀.ne_zero_iff (hdv.flDiv hp₀ (hρ.apply 3) hμ1) hdv,
    by by_cases hm : p + 2 = m
       · simp [hm]
       · rw [ite_eq_right hm, ite_eq_right hm]
         simp only [← hp₁.ne_zero_iff]⟩

private lemma calcStepDiagFL_pert {μ : ℝ} {ρ : RoundEnv} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hρ : ρ.BoundedBy μ) (m p : ℕ) (u₀ v₀ u₁ d₀ d₁ : ℝ) :
    let uT := u₀ * (1 + ρ.pert 0); let vT := v₀ * (1 + ρ.pert 2); let u₁T := u₁ * (1 + ρ.pert 1)
    let sT := calcStepDiagFL m p uT vT u₁T d₀ d₁ RoundEnv.zero
    let sH := calcStepDiagFL m p u₀ v₀ u₁ d₀ d₁ ρ
    RelApprox 1 μ u₀ uT ∧ RelApprox 1 μ v₀ vT ∧ RelApprox 1 μ u₁ u₁T ∧
      sH.d'₀ = sT.d'₀ ∧ sH.d'₁ = sT.d'₁ ∧ sH.u''₀ = sT.u''₀ ∧
      RelApprox 1 μ sT.v''₀ sH.v''₀ ∧ sH.u''₁ = sT.u''₁ := by
  intro uT vT u₁T sT sH
  have hp₀ : d₀ * uT = flMul d₀ u₀ (ρ.pert 0) := by dsimp [uT]; rw [flMul_def]; ring
  have hp₁ : d₁ * u₁T = flMul d₁ u₁ (ρ.pert 1) := by dsimp [u₁T]; rw [flMul_def]; ring
  have hdv : d₁ * vT = flMul d₁ v₀ (ρ.pert 2) := by dsimp [vT]; rw [flMul_def]; ring
  refine ⟨relApprox_one_round hμ0 hμ1 (hρ.apply 0), relApprox_one_round hμ0 hμ1 (hρ.apply 2),
    relApprox_one_round hμ0 hμ1 (hρ.apply 1), ?_⟩
  dsimp only [sT, sH, calcStepDiagFL]
  simp only [RoundEnv.zero_pert, flMul_zero_pert, flDiv_zero_pert, hp₀, hp₁, hdv]
  refine ⟨trivial, trivial, trivial, relApprox_ite Iff.rfl ?_
    (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ _)), trivial⟩
  rw [flDiv_def]; exact relApprox_one_round hμ0 hμ1 (hρ.apply 3)

/-- Floating-point diagonal pass-through step commuting `elemUpp2 n p u₀ v₀ u₁` rightward past
`B.diagFactor` into `elemUpp2 m p u''₀ v''₀ u''₁`. -/
def stepDiagBDFL {n m : ℕ} (p : ℕ) (hp1 : p + 1 < n) (hpm : p + 1 < m) (st : ℝ × ℝ × ℝ)
    (B : BDRep n m ℝ) (ρ : RoundEnv) : BDRep n m ℝ × (ℝ × ℝ × ℝ) :=
  let s := calcStepDiagFL m p st.1 st.2.1 st.2.2
    (B.g ⟨p, by omega⟩ ⟨p, by omega⟩) (B.g ⟨p + 1, hp1⟩ ⟨p + 1, hpm⟩) ρ
  ({ gBar := B.gBar
     g := of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = (j : ℕ) then
       if (i : ℕ) = p then s.d'₀ else if (i : ℕ) = p + 1 then s.d'₁ else B.g i j else B.g i j },
   (s.u''₀, s.v''₀, s.u''₁))

private lemma stepDiagBDFL_zero_eq {n m p : ℕ} (hp1 : p + 1 < n) (hpm : p + 1 < m)
    (st : ℝ × ℝ × ℝ) {B : BDRep n m ℝ}
    (hu₀ : 0 ≤ st.1) (hv₀ : 0 ≤ st.2.1) (hu₁ : 0 ≤ st.2.2) (hB : B.IsNonneg) :
    let res := stepDiagBDFL p hp1 hpm st B RoundEnv.zero
    res.1.IsNonneg ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ 0 ≤ res.2.2.2 ∧
      (p + 2 = m → res.2.2.2 = 1) ∧
      elemUpp2 n p st.1 st.2.1 st.2.2 * B.diagFactor =
        res.1.diagFactor * elemUpp2 m p res.2.1 res.2.2.1 res.2.2.2 := by
  set res := stepDiagBDFL p hp1 hpm st B RoundEnv.zero
  set s := calcStepDiagFL m p st.1 st.2.1 st.2.2
    (B.g ⟨p, by omega⟩ ⟨p, by omega⟩) (B.g ⟨p + 1, hp1⟩ ⟨p + 1, hpm⟩) RoundEnv.zero
  obtain ⟨hd'0, hd'1, hu''0, hv''0, hu''1, hlastD, eqD1, eqD2, eqD3⟩ :=
    calcStepDiagFL_zero_eqns m p hu₀ hv₀ hu₁ (hB.2 _ _) (hB.2 _ _)
  have hgD : ∀ (i : Fin n) (j : Fin m), res.1.g i j = if (i : ℕ) = (j : ℕ) then
      if (i : ℕ) = p then s.d'₀ else if (i : ℕ) = p + 1 then s.d'₁ else B.g i j
    else B.g i j := fun _ _ ↦ rfl
  refine ⟨⟨hB.1, fun i j ↦ by
      rw [hgD]; split_ifs; exacts [hd'0, hd'1, hB.2 i j, hB.2 i j]⟩,
    hu''0, hv''0, hu''1, hlastD, ?_⟩
  have hstD : res.2 = (s.u''₀, s.v''₀, s.u''₁) := rfl
  rw [hstD]; ext i j; rw [elemUpp2_mul_apply hp1, mul_elemUpp2_apply hpm]
  simp only [BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply, hgD]
  split_ifs <;> try (exfalso; omega)
  all_goals simp only [mul_zero, zero_mul, add_zero, zero_add]
  all_goals (first
    | (rw [show (⟨(i : ℕ), by omega⟩ : Fin n) = ⟨p, by omega⟩ from Fin.ext (by omega),
        show (⟨(i : ℕ), by omega⟩ : Fin m) = ⟨p, by omega⟩ from Fin.ext (by omega)]
       exact eqD1.symm)
    | exact eqD2.symm
    | (rw [show (⟨(i : ℕ), by omega⟩ : Fin n) = ⟨p + 1, hp1⟩ from Fin.ext (by omega),
        show (⟨(i : ℕ), by omega⟩ : Fin m) = ⟨p + 1, hpm⟩ from Fin.ext (by omega)]
       exact eqD3.symm))

lemma stepDiagBDFL_spec {n m p : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (hp1 : p + 1 < n) (hpm : p + 1 < m)
    {st₀ st : ℝ × ℝ × ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀0 : 0 ≤ st₀.1) (hv₀0 : 0 ≤ st₀.2.1) (hu₁0 : 0 ≤ st₀.2.2) (hB₀ : B₀.IsNonneg)
    (hps : BDRep.PosScaled B₀ B)
    (hpsu₀ : PosScale st₀.1 st.1) (hpsv₀ : PosScale st₀.2.1 st.2.1)
    (hpsu₁ : PosScale st₀.2.2 st.2.2) :
    let res₀ := stepDiagBDFL p hp1 hpm st₀ B₀ RoundEnv.zero
    let res := stepDiagBDFL p hp1 hpm st B ρ
    (∀ k, 1 ≤ k → res.1.lowerFactor k = B.lowerFactor k) ∧
      (∀ l, 1 ≤ l → res.1.upperFactor l = B.upperFactor l) ∧
      res₀.1.IsNonneg ∧ (res₀.2.1 = 0 ∨ res₀.2.1 = 1) ∧ 0 ≤ res₀.2.2.1 ∧
      (res₀.2.2.2 = 0 ∨ res₀.2.2.2 = 1) ∧ (p + 2 = m → res₀.2.2.2 = 1) ∧
      BDRep.PosScaled res₀.1 res.1 ∧
      res.2.1 = res₀.2.1 ∧ PosScale res₀.2.2.1 res.2.2.1 ∧ res.2.2.2 = res₀.2.2.2 ∧
      HasRelMinorPerturb (stepRelBound 8 μ)
        (elemUpp2 n p st.1 st.2.1 st.2.2 * B.diagFactor)
        (res.1.diagFactor * elemUpp2 m p res.2.1 res.2.2.1 res.2.2.2) := by
  intro res₀ res
  have hB : B.IsNonneg := hps.isNonneg hB₀
  have hu₀ : 0 ≤ st.1 := hpsu₀.nonneg hu₀0; have hv₀ : 0 ≤ st.2.1 := hpsv₀.nonneg hv₀0
  have hu₁ : 0 ≤ st.2.2 := hpsu₁.nonneg hu₁0
  have hps' := (BDRep.posScaled_def B₀ B).mp hps
  obtain ⟨h0_nn, _, h0v, _, h0last, _⟩ :=
    stepDiagBDFL_zero_eq hp1 hpm st₀ hu₀0 hv₀0 hu₁0 hB₀
  obtain ⟨h0u0_u, h0u1_u⟩ := calcStepDiagFL_unit m p st₀.1 st₀.2.1 st₀.2.2
    (B₀.g ⟨p, by omega⟩ ⟨p, by omega⟩) (B₀.g ⟨p + 1, hp1⟩ ⟨p + 1, hpm⟩) RoundEnv.zero
  obtain ⟨hpsd0, hpsd1, hpsu0, hpsv0', hpsu1⟩ :=
    calcStepDiagFL_posScale hμ1 hρ m p hpsu₀ hpsv₀ hpsu₁ (hps'.2 _ _) (hps'.2 _ _)
  obtain ⟨huT_r, hvT_r, hu₁T_r, hd0_eq, hd1_eq, hu''0_eq, hv''0_r, hu''1_eq⟩ :=
    calcStepDiagFL_pert hμ0 hμ1 hρ m p st.1 st.2.1 st.2.2
      (B.g ⟨p, by omega⟩ ⟨p, by omega⟩) (B.g ⟨p + 1, hp1⟩ ⟨p + 1, hpm⟩)
  let uT := st.1 * (1 + ρ.pert 0); let vT := st.2.1 * (1 + ρ.pert 2)
  let u₁T := st.2.2 * (1 + ρ.pert 1)
  set resT := stepDiagBDFL p hp1 hpm (uT, vT, u₁T) B RoundEnv.zero
  obtain ⟨hBT_nn, hTu0, hTv0, hTu1, _, hBT_eq⟩ := stepDiagBDFL_zero_eq hp1 hpm (uT, vT, u₁T)
    (relApprox_nonneg hμ1 hu₀ huT_r) (relApprox_nonneg hμ1 hv₀ hvT_r)
    (relApprox_nonneg hμ1 hu₁ hu₁T_r) hB
  refine ⟨fun k hk1 ↦ lowerFactor_congr_band hk1 (fun _ _ _ ↦ rfl) (fun i j _ ↦ by
      change (if (i : ℕ) = (j : ℕ) then _ else _) = _; exact ite_eq_right (by omega)),
    fun l hl1 ↦ upperFactor_congr_band hl1 (fun _ _ _ ↦ rfl) (fun i j _ ↦ by
      change (if (i : ℕ) = (j : ℕ) then _ else _) = _; exact ite_eq_right (by omega)),
    h0_nn, h0u0_u, h0v, h0u1_u, h0last,
    (BDRep.posScaled_def res₀.1 res.1).mpr ⟨fun i j ↦ hps'.1 i j, fun i j ↦ by
      dsimp only [res, res₀, stepDiagBDFL]; simp only [Matrix.of_apply]; split_ifs
      exacts [hpsd0, hpsd1, hps'.2 i j, hps'.2 i j]⟩,
    hpsu0, hpsv0', hpsu1, ?_⟩
  have h_in := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (isTotallyNonnegRect_elemUpp2 n p hu₀ hv₀ hu₁)
    (isTotallyNonnegRect_rectDiagMatrix fun _ ↦ hB.2 _ _)
    (hasRelMinorPerturb_elemUpp2 n p hμ0 hμ1 hu₀ hv₀ hu₁ huT_r hvT_r hu₁T_r)
    (refl_step μ B.diagFactor)
  rw [Nat.add_zero, hBT_eq] at h_in
  have hD_eq : res.1.diagFactor = resT.1.diagFactor := by
    refine diagFactor_congr_band fun i j hij ↦ ?_
    dsimp only [res, resT, stepDiagBDFL]; simp only [Matrix.of_apply, ite_eq_left hij]
    split_ifs <;> first | exact hd0_eq | exact hd1_eq | rfl
  have hE_out : HasRelMinorPerturb (stepRelBound (2 * 1) μ)
      (elemUpp2 m p resT.2.1 resT.2.2.1 resT.2.2.2)
      (elemUpp2 m p res.2.1 res.2.2.1 res.2.2.2) := by
    dsimp only [resT, res, stepDiagBDFL, uT, vT, u₁T]
    exact hasRelMinorPerturb_elemUpp2 m p hμ0 hμ1 hTu0 hTv0 hTu1
      (hu''0_eq ▸ relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ _)) hv''0_r
      (hu''1_eq ▸ relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ _))
  have h_out := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (isTotallyNonnegRect_rectDiagMatrix fun _ ↦ hBT_nn.2 _ _)
    (isTotallyNonnegRect_elemUpp2 m p hTu0 hTv0 hTu1)
    (hasRelMinorPerturb_of_eq (N := 0) hμ0 hμ1 hD_eq) hE_out
  rw [Nat.zero_add] at h_out
  exact (h_in.trans_stepRelBound hμ0 hμ1 h_out).mono (stepRelBound_mono_left (by omega) hμ0 hμ1)

/-- Floating-point diagonal and ascending upper pass-through completing the rightward propagation
of `elemUpp2 n p st.1 st.2.1 st.2.2` past `B.diagFactor` and `B`'s upper factors. -/
def stepElemUpp2DiagAndUpperFL {n m : ℕ} (p : ℕ) (hp1 : p + 1 < n) (st : ℝ × ℝ × ℝ)
    (B : BDRep n m ℝ) (ρ : RoundEnv) : BDRep n m ℝ :=
  if _ : m ≤ p then B
  else if _ : p + 1 = m then
    { gBar := B.gBar
      g := of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = p ∧ (j : ℕ) = p then flMul (B.g i j) st.1 (ρ.pert 0) else B.g i j }
  else
    let resD := stepDiagBDFL p hp1 (by omega) st B (ρ.sub 0)
    (sweepUpperStepsFL p 1 (m - 1 - p) resD (ρ.sub 1)).1

private lemma stepElemUpp2DiagAndUpperFL_unit {n m p : ℕ} (hp1 : p + 1 < n) (st : ℝ × ℝ × ℝ)
    {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (stepElemUpp2DiagAndUpperFL p hp1 st B ρ).IsUnitNormalized := by
  dsimp [stepElemUpp2DiagAndUpperFL]; split_ifs with hmp hm1
  · exact hB
  · exact hB
  · obtain ⟨hu0, hu1⟩ := calcStepDiagFL_unit m p st.1 st.2.1 st.2.2
      (B.g ⟨p, by omega⟩ ⟨p, by omega⟩) (B.g ⟨p + 1, hp1⟩ ⟨p + 1, by omega⟩) (ρ.sub 0)
    exact sweepUpperStepsFL_unit p 1 (m - 1 - p) _ (ρ.sub 1) le_rfl hu0 hu1 hB

private lemma stepElemUpp2DiagAndUpperFL_last_factors {n m p : ℕ} (f : Fin n → Fin m → ℝ)
    (B : BDRep n m ℝ) :
    let B' : BDRep n m ℝ :=
      { gBar := B.gBar
        g := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = p ∧ (j : ℕ) = p then f i j else B.g i j }
    rangeProdDesc 1 n B'.lowerFactor = rangeProdDesc 1 n B.lowerFactor ∧
      rangeProdAsc 1 m B'.upperFactor = rangeProdAsc 1 m B.upperFactor :=
  ⟨rangeProdDesc_congr fun _ hk1 _ ↦ lowerFactor_congr_band hk1 (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ by simp only [Matrix.of_apply]; exact ite_eq_right (by omega)),
    rangeProdAsc_congr fun _ hl1 _ ↦ upperFactor_congr_band hl1 (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ by simp only [Matrix.of_apply]; exact ite_eq_right (by omega))⟩

private lemma elemUpp2_mul_diagFactor_le {n m p : ℕ} (hp1 : p + 1 < n) (hmp : m ≤ p)
    (st : ℝ × ℝ × ℝ) (B : BDRep n m ℝ) :
    elemUpp2 n p st.1 st.2.1 st.2.2 * B.diagFactor = B.diagFactor := by
  ext i j; rw [elemUpp2_mul_apply hp1]
  simp only [BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply]
  have := j.2; split_ifs <;> try (exfalso; omega)
  all_goals simp

private lemma diagFactor_mul_pp_eq {n m p : ℕ} (hp1 : p + 1 < n) (hm1 : p + 1 = m)
    (st : ℝ × ℝ × ℝ) (f : Fin n → Fin m → ℝ) (c : ℝ) (B : BDRep n m ℝ)
    (hf : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = p → (j : ℕ) = p → f i j = c * B.g i j) :
    ({ gBar := B.gBar
       g := of fun (i : Fin n) (j : Fin m) ↦
         if (i : ℕ) = p ∧ (j : ℕ) = p then f i j else B.g i j } : BDRep n m ℝ).diagFactor =
      elemUpp2 n p c st.2.1 st.2.2 * B.diagFactor := by
  ext i j; rw [elemUpp2_mul_apply hp1]
  simp only [BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply, Matrix.of_apply]
  have := j.2; split_ifs <;> try (exfalso; omega)
  all_goals try rw [hf _ _ (by omega) (by omega)]
  all_goals simp

private lemma sweepUpper_split_eqs {n m p : ℕ} (hpm : p + 1 < m) (B resD1 resU1 : BDRep n m ℝ)
    (hD_L : ∀ k, 1 ≤ k → resD1.lowerFactor k = B.lowerFactor k)
    (hD_U : ∀ l, 1 ≤ l → resD1.upperFactor l = B.upperFactor l)
    (hU_L : ∀ k, 1 ≤ k → resU1.lowerFactor k = resD1.lowerFactor k)
    (hU_U : ∀ l', 1 ≤ l' → (l' < 1 ∨ 1 + (m - 1 - p) ≤ l') →
      resU1.upperFactor l' = resD1.upperFactor l') :
    rangeProdDesc 1 n resU1.lowerFactor = rangeProdDesc 1 n B.lowerFactor ∧
      rangeProdAsc 1 m B.upperFactor =
        rangeProdAsc 1 (m - p) resD1.upperFactor * rangeProdAsc (m - p) m resU1.upperFactor ∧
      resU1.eval = rangeProdDesc 1 n resU1.lowerFactor * resU1.diagFactor *
        rangeProdAsc 1 (m - p) resU1.upperFactor * rangeProdAsc (m - p) m resU1.upperFactor := by
  refine ⟨rangeProdDesc_congr fun k hk1 _ ↦ (hU_L k hk1).trans (hD_L k hk1), ?_, ?_⟩
  · rw [← rangeProdAsc_mul_rangeProdAsc (by omega : 1 ≤ m - p) (by omega : m - p ≤ m)]
    exact congrArg₂ (· * ·) (rangeProdAsc_congr fun l hl1 _ ↦ (hD_U l hl1).symm)
      (rangeProdAsc_congr fun l _ _ ↦
        ((hU_U l (by omega) (Or.inr (by omega))).trans (hD_U l (by omega))).symm)
  · rw [BDRep.eval_def, Matrix.mul_assoc (rangeProdDesc 1 n _ * _),
      rangeProdAsc_mul_rangeProdAsc (by omega : 1 ≤ m - p) (by omega : m - p ≤ m)]

private lemma stepElemUpp2DiagAndUpperFL_spec {n m p : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (hp1 : p + 1 < n)
    {st₀ st : ℝ × ℝ × ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀0 : 0 ≤ st₀.1) (hv₀0 : 0 ≤ st₀.2.1) (hu₁0 : 0 ≤ st₀.2.2)
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized) (hps : BDRep.PosScaled B₀ B)
    (hpsu₀ : PosScale st₀.1 st.1) (hpsv₀ : PosScale st₀.2.1 st.2.1)
    (hpsu₁ : PosScale st₀.2.2 st.2.2) :
    let res₀ := stepElemUpp2DiagAndUpperFL p hp1 st₀ B₀ RoundEnv.zero
    let res := stepElemUpp2DiagAndUpperFL p hp1 st B ρ
    BDRep.PosScaled res₀ res ∧
      HasRelMinorPerturb (stepRelBound (8 + 30 * (m - 1 - p)) μ)
        (rangeProdDesc 1 n B.lowerFactor * (elemUpp2 n p st.1 st.2.1 st.2.2 * B.diagFactor) *
          rangeProdAsc 1 m B.upperFactor)
        res.eval := by
  intro res₀ res
  have hB : B.IsNonneg := hps.isNonneg hB₀
  have hu₀ : 0 ≤ st.1 := hpsu₀.nonneg hu₀0; have hv₀ : 0 ≤ st.2.1 := hpsv₀.nonneg hv₀0
  have hu₁ : 0 ≤ st.2.2 := hpsu₁.nonneg hu₁0
  have hps' := (BDRep.posScaled_def B₀ B).mp hps
  have hcn_L : (rangeProdDesc 1 n B.lowerFactor).IsTotallyNonnegRect :=
    isTotallyNonnegRect_rangeProdDesc fun _ hk1 _ ↦ lowerFactor_isTotallyNonnegRect hB hk1
  have hcn_U : (rangeProdAsc 1 m B.upperFactor).IsTotallyNonnegRect :=
    isTotallyNonnegRect_rangeProdAsc fun _ hl1 _ ↦ upperFactor_isTotallyNonnegRect hB hl1
  have hcn_D : B.diagFactor.IsTotallyNonnegRect :=
    isTotallyNonnegRect_rectDiagMatrix fun _ ↦ hB.2 _ _
  dsimp only [res₀, res, stepElemUpp2DiagAndUpperFL]
  by_cases hmp : m ≤ p
  · rw [dite_eq_left hmp, dite_eq_left hmp, elemUpp2_mul_diagFactor_le hp1 hmp, ← BDRep.eval_def]
    exact ⟨hps, hasRelMinorPerturb_of_eq hμ0 hμ1 rfl⟩
  · rw [dite_eq_right hmp, dite_eq_right hmp]
    by_cases hm1 : p + 1 = m
    · rw [dite_eq_left hm1, dite_eq_left hm1]
      set B₀' : BDRep n m ℝ := ⟨B₀.gBar, of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = p ∧ (j : ℕ) = p then flMul (B₀.g i j) st₀.1 (RoundEnv.zero.pert 0)
        else B₀.g i j⟩
      set B' : BDRep n m ℝ := ⟨B.gBar, of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = p ∧ (j : ℕ) = p then flMul (B.g i j) st.1 (ρ.pert 0) else B.g i j⟩
      refine ⟨(BDRep.posScaled_def B₀' B').mpr ⟨fun i j ↦ hps'.1 i j, fun i j ↦ by
        dsimp only [B₀', B']; simp only [Matrix.of_apply, RoundEnv.zero_pert, flMul_zero_pert]
        split_ifs; exacts [(hps'.2 i j).flMul hpsu₀ (hρ.apply 0) hμ1, hps'.2 i j]⟩, ?_⟩
      obtain ⟨hLf, hUf⟩ := stepElemUpp2DiagAndUpperFL_last_factors (p := p)
        (fun i j ↦ flMul (B.g i j) st.1 (ρ.pert 0)) B
      let uT := st.1 * (1 + ρ.pert 0)
      have hD : B'.diagFactor = elemUpp2 n p uT st.2.1 st.2.2 * B.diagFactor :=
        diagFactor_mul_pp_eq hp1 hm1 st _ uT B fun _ _ _ _ ↦ by rw [flMul_def]; dsimp [uT]; ring
      rw [BDRep.eval_def, hLf, hUf, hD]
      have hE : HasRelMinorPerturb (stepRelBound 2 μ)
          (elemUpp2 n p st.1 st.2.1 st.2.2) (elemUpp2 n p uT st.2.1 st.2.2) :=
        hasRelMinorPerturb_elemUpp2 n p hμ0 hμ1 hu₀ hv₀ hu₁
          (relApprox_one_round hμ0 hμ1 (hρ.apply 0))
          (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ _))
          (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ _))
      have hLDE := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcn_L
        ((isTotallyNonnegRect_elemUpp2 n p hu₀ hv₀ hu₁).mul hcn_D)
        (refl_step μ (rangeProdDesc 1 n B.lowerFactor))
        (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
          (isTotallyNonnegRect_elemUpp2 n p hu₀ hv₀ hu₁) hcn_D hE (refl_step μ B.diagFactor))
      exact (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
        (hcn_L.mul ((isTotallyNonnegRect_elemUpp2 n p hu₀ hv₀ hu₁).mul hcn_D)) hcn_U hLDE
        (refl_step μ (rangeProdAsc 1 m B.upperFactor))).mono
        (stepRelBound_mono_left (by omega) hμ0 hμ1)
    · rw [dite_eq_right hm1, dite_eq_right hm1]; have hpm : p + 1 < m := by omega
      obtain ⟨hD_L, hD_U, hD0_nn, hDu0_u, hDv0_0, hDu1_u, hD0_last,
        hD_ps, hDs1, hDs2, hDs3, hD_pert⟩ :=
        stepDiagBDFL_spec hμ0 hμ1 (hρ.sub 0) hp1 hpm hu₀0 hv₀0 hu₁0 hB₀ hps hpsu₀ hpsv₀ hpsu₁
      set resD₀ := stepDiagBDFL p hp1 hpm st₀ B₀ RoundEnv.zero
      set resD := stepDiagBDFL p hp1 hpm st B (ρ.sub 0)
      have hD0_u : resD₀.1.IsUnitNormalized := fun i j hij ↦ by
        have hgBar : resD₀.1.gBar i j = B₀.gBar i j := rfl; rw [hgBar]; exact hB₀_u i j hij
      obtain ⟨hU_L, hU_D, hU_U, hU0_nn, _, _, _, _, hU_ps, _, _, hU_end, hU_pert⟩ :=
        sweepUpperStepsFL_spec hp1 hμ0 hμ1 1 (m - 1 - p) resD₀ resD (ρ.sub 1)
          (hρ.sub 1) le_rfl (by omega) hDu0_u hDv0_0 hDu1_u
          (fun hm2 ↦ hD0_last (by omega)) hD0_nn hD0_u hD_ps hDs1 hDs2 hDs3
      set resU := sweepUpperStepsFL p 1 (m - 1 - p) resD (ρ.sub 1)
      rw [RoundEnv.sub_zero, RoundEnv.sub_zero]; refine ⟨hU_ps, ?_⟩
      have hD_nn : resD.1.IsNonneg := hD_ps.isNonneg hD0_nn
      have hU_nn : resU.1.IsNonneg := hU_ps.isNonneg hU0_nn
      obtain ⟨hL_eq, hU_split, hrhs⟩ :=
        sweepUpper_split_eqs hpm B resD.1 resU.1 hD_L hD_U hU_L hU_U
      have hU_one : elemUpp2 m (p + 1 + (m - 1 - p) - 1) resU.2.1 resU.2.2.1
          (if m - 1 - p = 0 then resD.2.2.2 else 1) = 1 := by
        rw [ite_eq_right (by omega), elemUpp2_one_right, hU_end (by omega) (by omega)]
        exact elemUpp_one_of_succ_eq (by omega) _
      rw [hU_one, Matrix.mul_one, show p + 1 - 1 = p by omega,
        show 1 + (m - 1 - p) = m - p by omega] at hU_pert
      have h1' := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
        (hcn_L.mul ((isTotallyNonnegRect_elemUpp2 n p hu₀ hv₀ hu₁).mul hcn_D)) hcn_U
        (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcn_L
          ((isTotallyNonnegRect_elemUpp2 n p hu₀ hv₀ hu₁).mul hcn_D)
          (refl_step μ (rangeProdDesc 1 n B.lowerFactor)) hD_pert)
        (refl_step μ (rangeProdAsc 1 m B.upperFactor))
      rw [Nat.zero_add, Nat.add_zero] at h1'
      have hcn_UL : (rangeProdDesc 1 n resU.1.lowerFactor).IsTotallyNonnegRect :=
        isTotallyNonnegRect_rangeProdDesc fun _ hk1 _ ↦ lowerFactor_isTotallyNonnegRect hU_nn hk1
      have hcn_UD : resU.1.diagFactor.IsTotallyNonnegRect :=
        isTotallyNonnegRect_rectDiagMatrix fun _ ↦ hU_nn.2 _ _
      have hcn_DU : (elemUpp2 m p resD.2.1 resD.2.2.1 resD.2.2.2 *
          rangeProdAsc 1 (m - p) resD.1.upperFactor).IsTotallyNonnegRect :=
        (isTotallyNonnegRect_elemUpp2 m p (hDs1 ▸ zero_le_of_zero_or_one hDu0_u)
          (hDs2.nonneg hDv0_0) (hDs3 ▸ zero_le_of_zero_or_one hDu1_u)).mul
          (isTotallyNonnegRect_rangeProdAsc fun l _ _ ↦
            upperFactor_isTotallyNonnegRect hD_nn (by omega))
      have h2' := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 ((hcn_UL.mul hcn_UD).mul hcn_DU)
        (isTotallyNonnegRect_rangeProdAsc fun l _ _ ↦
          upperFactor_isTotallyNonnegRect hU_nn (by omega))
        (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hcn_UL.mul hcn_UD) hcn_DU
          (refl_step μ (rangeProdDesc 1 n resU.1.lowerFactor * resU.1.diagFactor)) hU_pert)
        (refl_step μ (rangeProdAsc (m - p) m resU.1.upperFactor))
      rw [Nat.zero_add, Nat.add_zero, ← hrhs] at h2'
      rw [show rangeProdDesc 1 n B.lowerFactor *
            (resD.1.diagFactor * elemUpp2 m p resD.2.1 resD.2.2.1 resD.2.2.2) *
            rangeProdAsc 1 m B.upperFactor =
          rangeProdDesc 1 n resU.1.lowerFactor * resU.1.diagFactor *
            (elemUpp2 m p resD.2.1 resD.2.2.1 resD.2.2.2 *
              rangeProdAsc 1 (m - p) resD.1.upperFactor) *
            rangeProdAsc (m - p) m resU.1.upperFactor by
          rw [hL_eq, hU_D, hU_split]; simp only [Matrix.mul_assoc]] at h1'
      exact h1'.trans_stepRelBound hμ0 hμ1 h2'

private lemma sweepUpperStepsFL_zero_eq {n m p : ℕ} (hp1 : p + 1 < n) :
    ∀ (lStart d : ℕ) (acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)), 1 ≤ lStart → p + lStart + d ≤ m →
      0 ≤ acc.2.1 → 0 ≤ acc.2.2.1 → 0 ≤ acc.2.2.2 →
      (p + lStart + 1 = m → acc.2.2.2 = 1) → acc.1.IsNonneg →
      let res := sweepUpperStepsFL p lStart d acc RoundEnv.zero
      (∀ k, 1 ≤ k → res.1.lowerFactor k = acc.1.lowerFactor k) ∧
        res.1.diagFactor = acc.1.diagFactor ∧
        (∀ l', 1 ≤ l' → (l' < lStart ∨ lStart + d ≤ l') →
          res.1.upperFactor l' = acc.1.upperFactor l') ∧
        res.1.IsNonneg ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧
        (0 < d → p + lStart + d = m → res.2.1 = 1) ∧
        elemUpp2 m (p + lStart - 1) acc.2.1 acc.2.2.1 acc.2.2.2 *
            rangeProdAsc lStart (lStart + d) acc.1.upperFactor =
          rangeProdAsc lStart (lStart + d) res.1.upperFactor *
            elemUpp2 m (p + lStart + d - 1) res.2.1 res.2.2.1 (if d = 0 then acc.2.2.2 else 1)
  | _, 0, acc, _, _, hu0, hv0, _, _, hB =>
    ⟨fun _ _ ↦ rfl, rfl, fun _ _ _ ↦ rfl, hB, hu0, hv0, fun h _ ↦ by omega,
      by simp [sweepUpperStepsFL]⟩
  | lStart, d + 1, acc, hl1, hdm, hu0, hv0, hu1, hlast1, hB => by
    obtain ⟨hm_L, hm_D, hm_U⟩ := stepElemUpp2UpperFL_factors_eq p hl1 acc.2 acc.1 RoundEnv.zero
    obtain ⟨hm_nn, hmu0, hmv0, hmu2, hm_end, hm_eq⟩ :=
      stepElemUpp2UpperFL_zero_eq hp1 hl1 (by omega) acc.2 hu0 hv0 hu1 hlast1 hB
    set mid := stepElemUpp2UpperFL p lStart acc.2 acc.1 RoundEnv.zero
    obtain ⟨hr_L, hr_D, hr_U, hr_nn, hru0, hrv0, hr_end, hr_eq⟩ :=
      sweepUpperStepsFL_zero_eq hp1 (lStart + 1) d mid (by omega) (by omega)
        hmu0 hmv0 (hmu2 ▸ zero_le_one) (fun _ ↦ hmu2) hm_nn
    rw [sweepUpperStepsFL, RoundEnv.sub_zero, RoundEnv.sub_zero]
    refine ⟨fun k hk1 ↦ (hr_L k hk1).trans (hm_L k hk1), hr_D.trans hm_D,
      fun l' hl1' _ ↦ (hr_U l' hl1' (by omega)).trans (hm_U l' hl1' (by omega)),
      hr_nn, hru0, hrv0, fun _ h ↦ ?_, ?_⟩
    · rcases eq_or_ne d 0 with rfl | _; exacts [hm_end (by omega), hr_end (by omega) (by omega)]
    · have hrest : rangeProdAsc (lStart + 1) (lStart + 1 + d) acc.1.upperFactor =
          rangeProdAsc (lStart + 1) (lStart + 1 + d) mid.1.upperFactor :=
        rangeProdAsc_congr fun l _ _ ↦ (hm_U l (by omega) (by omega)).symm
      rw [hmu2, ite_self] at hr_eq
      rw [show lStart + (d + 1) = lStart + 1 + d by omega,
        rangeProdAsc_succ_left (by omega : lStart < lStart + 1 + d),
        rangeProdAsc_succ_left (by omega : lStart < lStart + 1 + d), ← Matrix.mul_assoc, hm_eq,
        show p + lStart - 1 + 1 = p + (lStart + 1) - 1 by omega, hrest, Matrix.mul_assoc, hr_eq,
        show p + (lStart + 1) + d - 1 = p + lStart + (d + 1) - 1 by omega,
        ite_eq_right (Nat.succ_ne_zero d), ← hr_U lStart hl1 (Or.inl (Nat.lt_succ_self lStart)),
        Matrix.mul_assoc]

private lemma stepElemUpp2DiagAndUpperFL_zero_eq {n m p : ℕ} (hp1 : p + 1 < n) (st : ℝ × ℝ × ℝ)
    {B : BDRep n m ℝ} (hu₀ : 0 ≤ st.1) (hv₀ : 0 ≤ st.2.1) (hu₁ : 0 ≤ st.2.2) (hB : B.IsNonneg) :
    let res := stepElemUpp2DiagAndUpperFL p hp1 st B RoundEnv.zero
    res.IsNonneg ∧ res.eval =
      rangeProdDesc 1 n B.lowerFactor * (elemUpp2 n p st.1 st.2.1 st.2.2 * B.diagFactor) *
        rangeProdAsc 1 m B.upperFactor := by
  dsimp only [stepElemUpp2DiagAndUpperFL]
  by_cases hmp : m ≤ p
  · rw [dite_eq_left hmp, elemUpp2_mul_diagFactor_le hp1 hmp, BDRep.eval_def]; exact ⟨hB, rfl⟩
  · rw [dite_eq_right hmp]; by_cases hm1 : p + 1 = m
    · rw [dite_eq_left hm1]
      set B' : BDRep n m ℝ := ⟨B.gBar, of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = p ∧ (j : ℕ) = p then flMul (B.g i j) st.1 (RoundEnv.zero.pert 0)
        else B.g i j⟩
      refine ⟨⟨hB.1, fun i j ↦ by
        dsimp only [B']; simp only [Matrix.of_apply, RoundEnv.zero_pert, flMul_zero_pert]
        split_ifs; exacts [mul_nonneg (hB.2 i j) hu₀, hB.2 i j]⟩, ?_⟩
      obtain ⟨hLf, hUf⟩ := stepElemUpp2DiagAndUpperFL_last_factors (p := p)
        (fun i j ↦ flMul (B.g i j) st.1 (RoundEnv.zero.pert 0)) B
      have hD : B'.diagFactor = elemUpp2 n p st.1 st.2.1 st.2.2 * B.diagFactor :=
        diagFactor_mul_pp_eq hp1 hm1 st _ st.1 B fun _ _ _ _ ↦ by
          rw [RoundEnv.zero_pert, flMul_zero_pert, mul_comm]
      rw [BDRep.eval_def, hLf, hUf, hD]
    · rw [dite_eq_right hm1, RoundEnv.sub_zero, RoundEnv.sub_zero]
      have hpm : p + 1 < m := by omega
      set resD := stepDiagBDFL p hp1 hpm st B RoundEnv.zero
      obtain ⟨hD_nn, hDu0, hDv0, hDu1, hDlast, hD_eq⟩ :=
        stepDiagBDFL_zero_eq hp1 hpm st hu₀ hv₀ hu₁ hB
      have hD_L : ∀ k, 1 ≤ k → resD.1.lowerFactor k = B.lowerFactor k := fun k hk1 ↦
        lowerFactor_congr_band hk1 (fun _ _ _ ↦ rfl) fun _ _ _ ↦
          (ite_eq_right (by omega) : (if _ then _ else _) = _)
      have hD_U : ∀ l, 1 ≤ l → resD.1.upperFactor l = B.upperFactor l := fun l hl1 ↦
        upperFactor_congr_band hl1 (fun _ _ _ ↦ rfl) fun _ _ _ ↦
          (ite_eq_right (by omega) : (if _ then _ else _) = _)
      obtain ⟨hU_L, hU_D, hU_U, hU_nn, _, _, hU_end, hU_eq⟩ :=
        sweepUpperStepsFL_zero_eq hp1 1 (m - 1 - p) resD le_rfl (by omega)
          hDu0 hDv0 hDu1 (fun hm2 ↦ hDlast (by omega)) hD_nn
      set resU := sweepUpperStepsFL p 1 (m - 1 - p) resD RoundEnv.zero
      refine ⟨hU_nn, ?_⟩
      have hU_one : elemUpp2 m (p + 1 + (m - 1 - p) - 1) resU.2.1 resU.2.2.1
          (if m - 1 - p = 0 then resD.2.2.2 else 1) = 1 := by
        rw [ite_eq_right (by omega), elemUpp2_one_right, hU_end (by omega) (by omega)]
        exact elemUpp_one_of_succ_eq (by omega) _
      rw [hU_one, Matrix.mul_one, show p + 1 - 1 = p by omega,
        show 1 + (m - 1 - p) = m - p by omega] at hU_eq
      obtain ⟨hL_eq, hU_split, hrhs⟩ :=
        sweepUpper_split_eqs hpm B resD.1 resU.1 hD_L hD_U hU_L hU_U
      rw [hrhs, hL_eq, hU_D, Matrix.mul_assoc (rangeProdDesc 1 n B.lowerFactor) resD.1.diagFactor,
        ← hU_eq, ← Matrix.mul_assoc resD.1.diagFactor, ← hD_eq, hU_split]
      simp only [Matrix.mul_assoc]

end DiagAndUpperPassThroughFL

/-! ### 3. Local $O(m)$ floating-point elementary upper update `leftMulElemUppBDFL` -/

section LeftMulElemUppFL

private lemma sweepLowerStepsFL_split_eqs {n m : ℕ} (p : ℕ) (hp1 : p + 1 < n)
    (u v u' v' u₁' : ℝ) {B B' : BDRep n m ℝ}
    (hLf : ∀ k', 1 ≤ k' → (k' < max 1 (p + 1 - m) ∨ min (n - 1) (p + 2) + 1 ≤ k') →
      B'.lowerFactor k' = B.lowerFactor k')
    (hD : B'.diagFactor = B.diagFactor)
    (hU : ∀ l, 1 ≤ l → B'.upperFactor l = B.upperFactor l) :
    let kLo := max 1 (p + 1 - m); let kHi := min (n - 1) (p + 2)
    (rangeProdDesc (kHi + 1) n B'.lowerFactor *
        (elemUpp2 n p u v 1 * rangeProdDesc kLo (kHi + 1) B.lowerFactor) *
        (rangeProdDesc 1 kLo B.lowerFactor * B.diagFactor * rangeProdAsc 1 m B.upperFactor) =
      elemUpp n p u v * B.eval) ∧
    (rangeProdDesc (kHi + 1) n B'.lowerFactor *
        (rangeProdDesc kLo (kHi + 1) B'.lowerFactor * elemUpp2 n p u' v' u₁') *
        (rangeProdDesc 1 kLo B.lowerFactor * B.diagFactor * rangeProdAsc 1 m B.upperFactor) =
      rangeProdDesc 1 n B'.lowerFactor * (elemUpp2 n p u' v' u₁' * B'.diagFactor) *
        rangeProdAsc 1 m B'.upperFactor) := by
  intro kLo kHi
  have hk : 1 ≤ kLo ∧ kLo ≤ kHi + 1 ∧ kHi + 1 ≤ n := ⟨by omega, by omega, by omega⟩
  have hcomm_hi : ∀ d, kHi + 1 + d ≤ n →
      elemUpp2 n p u v 1 * rangeProdDesc (kHi + 1) (kHi + 1 + d) B.lowerFactor =
        rangeProdDesc (kHi + 1) (kHi + 1 + d) B'.lowerFactor * elemUpp2 n p u v 1 := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hdn; let c := kHi + 1 + d
      have hdisj : ∀ q, p ≤ q + 1 → q ≤ p + 1 →
          ¬ (c - 1 ≤ q ∧ q < min (n - 1) (m + c - 1)) := by dsimp [c, kHi]; omega
      rw [show (kHi + 1) + (d + 1) = c + 1 from rfl,
        rangeProdDesc_succ_right (Nat.le_add_right _ d),
        rangeProdDesc_succ_right (Nat.le_add_right _ d), ← Matrix.mul_assoc,
        B.lowerFactor_def, elemUpp2_mul_bilow_comm hp1 _ _ _ _ _ hdisj, ← B.lowerFactor_def,
        ← hLf c (by omega) (Or.inr (by omega)), Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc]
  have hcomm_lo : ∀ d, 1 + d ≤ kLo →
      elemUpp2 n p u' v' u₁' * rangeProdDesc 1 (1 + d) B.lowerFactor =
        rangeProdDesc 1 (1 + d) B'.lowerFactor * elemUpp2 n p u' v' u₁' := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hdk; let c := 1 + d
      have hdisj : ∀ q, p ≤ q + 1 → q ≤ p + 1 →
          ¬ (c - 1 ≤ q ∧ q < min (n - 1) (m + c - 1)) := by dsimp [c, kLo] at *; omega
      rw [show 1 + (d + 1) = c + 1 from rfl,
        rangeProdDesc_succ_right (Nat.le_add_right 1 d),
        rangeProdDesc_succ_right (Nat.le_add_right 1 d), ← Matrix.mul_assoc,
        B.lowerFactor_def, elemUpp2_mul_bilow_comm hp1 _ _ _ _ _ hdisj, ← B.lowerFactor_def,
        ← hLf c (by omega) (Or.inl (by omega)), Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc]
  have h1 := hcomm_hi (n - (kHi + 1)) (by omega)
  have h2 := hcomm_lo (kLo - 1) (by omega)
  rw [show kHi + 1 + (n - (kHi + 1)) = n by omega] at h1
  rw [show 1 + (kLo - 1) = kLo by dsimp [kLo]; omega] at h2
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc (rangeProdDesc (kHi + 1) n _), ← h1, ← elemUpp2_one_right,
      BDRep.eval_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rangeProdDesc kLo (kHi + 1) _) (rangeProdDesc 1 kLo _),
      rangeProdDesc_mul_rangeProdDesc hk.1 hk.2.1,
      ← Matrix.mul_assoc (rangeProdDesc (kHi + 1) n _) (rangeProdDesc 1 (kHi + 1) _),
      rangeProdDesc_mul_rangeProdDesc (le_trans hk.1 hk.2.1) hk.2.2]
  · have hUs : rangeProdAsc 1 m B'.upperFactor = rangeProdAsc 1 m B.upperFactor :=
      rangeProdAsc_congr fun l hl1 _ ↦ hU l hl1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (elemUpp2 n p u' v' u₁') (rangeProdDesc 1 kLo _), h2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rangeProdDesc kLo (kHi + 1) _) (rangeProdDesc 1 kLo _),
      rangeProdDesc_mul_rangeProdDesc hk.1 hk.2.1,
      ← Matrix.mul_assoc (rangeProdDesc (kHi + 1) n _) (rangeProdDesc 1 (kHi + 1) _),
      rangeProdDesc_mul_rangeProdDesc (le_trans hk.1 hk.2.1) hk.2.2, hD, hUs]

/-- Local $O(m)$ subtraction-free floating-point left-multiplication of `B : BDRep n m ℝ` by the
elementary upper bidiagonal matrix `elemUpp n p u v`. -/
def leftMulElemUppBDFL {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  if _ : n ≤ p then B
  else if _ : p + 1 = n then B.scaleLastRowFL u (ρ.sub 0)
  else
    let kLo := max 1 (p + 1 - m); let kHi := min (n - 1) (p + 2)
    let resL := sweepLowerStepsFL p kLo (kHi + 1 - kLo) (B, (u, v, 1)) (ρ.sub 0)
    stepElemUpp2DiagAndUpperFL p (by omega) resL.2 resL.1 (ρ.sub 1)

/-- Unit-normalization preservation of `leftMulElemUppBDFL`. -/
theorem leftMulElemUppBDFL_isUnitNormalized {n m : ℕ} (p : ℕ) (u v : ℝ) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (leftMulElemUppBDFL p u v B ρ).IsUnitNormalized := by
  dsimp [leftMulElemUppBDFL]; split_ifs
  · exact hB
  · exact fun i j hij ↦ by rw [BDRep.scaleLastRowFL_gBar]; exact hB i j hij
  · exact stepElemUpp2DiagAndUpperFL_unit _ _
      (sweepLowerStepsFL_unit p _ _ (B, (u, v, 1)) (ρ.sub 0) hB) (ρ.sub 1)

/-- Exact zero-rounding identity for `leftMulElemUppBDFL`, matching `leftMulElemUppBD` in both
nonnegativity and matrix evaluation. -/
theorem leftMulElemUppBDFL_zero_eq {n m : ℕ} (p : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {B : BDRep n m ℝ} (hB : B.IsNonneg) :
    (leftMulElemUppBDFL p u v B RoundEnv.zero).IsNonneg ∧
      (leftMulElemUppBDFL p u v B RoundEnv.zero).eval = elemUpp n p u v * B.eval ∧
      (leftMulElemUppBDFL p u v B RoundEnv.zero).eval = (leftMulElemUppBD p u v B).eval := by
  have hmain : (leftMulElemUppBDFL p u v B RoundEnv.zero).IsNonneg ∧
      (leftMulElemUppBDFL p u v B RoundEnv.zero).eval = elemUpp n p u v * B.eval := by
    dsimp [leftMulElemUppBDFL]; by_cases hnp : n ≤ p
    · rw [dite_eq_left hnp]; exact ⟨hB, by rw [elemUpp_of_dim_le hnp, Matrix.one_mul]⟩
    · rw [dite_eq_right hnp]; by_cases hp_last : p + 1 = n
      · rw [dite_eq_left hp_last, RoundEnv.sub_zero, BDRep.scaleLastRowFL_zero]
        exact ⟨B.scaleLastRow_isNonneg hu hB,
          by rw [B.scaleLastRow_eval, elemUpp_eq_lastDiag_of_succ_eq hp_last]⟩
      · rw [dite_eq_right hp_last, RoundEnv.sub_zero, RoundEnv.sub_zero]
        have hp1 : p + 1 < n := by omega
        let kLo := max 1 (p + 1 - m); let kHi := min (n - 1) (p + 2)
        have hk : 1 ≤ kLo ∧ kLo ≤ kHi + 1 ∧ kHi + 1 ≤ n := ⟨by omega, by omega, by omega⟩
        obtain ⟨hL_Lf, hL_D, hL_U, hBL_nn, hu0, hv0, hu1, _, _, _, _, hL_pert⟩ :=
          sweepLowerStepsFL_spec hp1 hk.1 le_rfl zero_lt_one (kHi + 1 - kLo)
            (B, (u, v, 1)) (B, (u, v, 1)) RoundEnv.zero (RoundEnv.boundedBy_zero le_rfl)
            (by omega) hu hv zero_le_one hB (BDRep.PosScaled.refl B) (.refl u) (.refl v) (.refl 1)
        set resL := sweepLowerStepsFL p kLo (kHi + 1 - kLo) (B, (u, v, 1)) RoundEnv.zero
        rw [stepRelBound_zero_right] at hL_pert
        have hL_mid := hL_pert.eq_of_zero.symm
        rw [show kLo + (kHi + 1 - kLo) = kHi + 1 by omega] at hL_Lf hL_mid
        dsimp only at hL_Lf hL_D hL_U hL_mid
        obtain ⟨hsplit1, hsplit2⟩ :=
          sweepLowerStepsFL_split_eqs p hp1 u v resL.2.1 resL.2.2.1 resL.2.2.2 hL_Lf hL_D hL_U
        obtain ⟨hDU_nn, hDU_eval⟩ :=
          stepElemUpp2DiagAndUpperFL_zero_eq hp1 resL.2 hu0 hv0 hu1 hBL_nn
        exact ⟨hDU_nn, by rw [hDU_eval, ← hsplit2, ← hL_mid, hsplit1]⟩
  exact ⟨hmain.1, hmain.2, hmain.2.trans (leftMulElemUppBD_eval p hu hv hB).symm⟩

/-- Full floating-point specification of `leftMulElemUppBDFL`: preserves unit-normalization,
nonnegativity, positive scaling relative to `RoundEnv.zero`, and $O(m \mu)$ compound-minor
accuracy. -/
theorem leftMulElemUppBDFL_spec {n m : ℕ} (p : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u v : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsu : PosScale u₀ u) (hpsv : PosScale v₀ v) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := leftMulElemUppBDFL p u₀ v₀ B₀ RoundEnv.zero
    let res := leftMulElemUppBDFL p u v B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = elemUpp n p u₀ v₀ * B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (60 * (m + 1)) μ)
        (elemUpp n p u v * B.eval) res.eval := by
  intro res₀ res
  obtain ⟨h0_nn, h0_eval, _⟩ := leftMulElemUppBDFL_zero_eq p hu₀ hv₀ hB₀
  have h0_u : res₀.IsUnitNormalized := leftMulElemUppBDFL_isUnitNormalized p u₀ v₀ hB₀_u _
  have hps_res : BDRep.PosScaled res₀ res ∧
      HasRelMinorPerturb (stepRelBound (60 * (m + 1)) μ)
        (elemUpp n p u v * B.eval) res.eval := by
    have hB : B.IsNonneg := hpsB.isNonneg hB₀
    have hu : 0 ≤ u := hpsu.nonneg hu₀; have hv : 0 ≤ v := hpsv.nonneg hv₀
    dsimp only [res₀, res, leftMulElemUppBDFL]
    by_cases hnp : n ≤ p
    · rw [dite_eq_left hnp, dite_eq_left hnp]
      exact ⟨hpsB, hasRelMinorPerturb_of_eq hμ0 hμ1 (by rw [elemUpp_of_dim_le hnp, Matrix.one_mul])⟩
    · rw [dite_eq_right hnp, dite_eq_right hnp]
      by_cases hp_last : p + 1 = n
      · rw [dite_eq_left hp_last, dite_eq_left hp_last, RoundEnv.sub_zero,
          BDRep.scaleLastRowFL_zero]
        obtain ⟨hps_s, hpert_s⟩ := scaleLastRowFL_spec hμ0 hμ1 (hρ.sub 0) hu
          (relApprox_refl μ u) hpsu hB hpsB
        rw [← elemUpp_eq_lastDiag_of_succ_eq hp_last] at hpert_s
        exact ⟨hps_s, hpert_s.mono (stepRelBound_mono_left (by omega) hμ0 hμ1)⟩
      · rw [dite_eq_right hp_last, dite_eq_right hp_last, RoundEnv.sub_zero, RoundEnv.sub_zero]
        have hp1 : p + 1 < n := by omega
        let kLo := max 1 (p + 1 - m); let kHi := min (n - 1) (p + 2)
        have hk : 1 ≤ kLo ∧ kLo ≤ kHi + 1 ∧ kHi + 1 ≤ n := ⟨by omega, by omega, by omega⟩
        obtain ⟨hL_Lf, hL_D, hL_U, hL0_nn, hL0_u0, hL0_v0, hL0_u1,
          hL_ps, hLs1, hLs2, hLs3, hL_pert⟩ :=
          sweepLowerStepsFL_spec hp1 hk.1 hμ0 hμ1 (kHi + 1 - kLo)
            (B₀, (u₀, v₀, 1)) (B, (u, v, 1)) (ρ.sub 0) (hρ.sub 0) (by omega)
            hu₀ hv₀ zero_le_one hB₀ hpsB hpsu hpsv (.refl 1)
        set resL₀ := sweepLowerStepsFL p kLo (kHi + 1 - kLo) (B₀, (u₀, v₀, 1)) RoundEnv.zero
        set resL := sweepLowerStepsFL p kLo (kHi + 1 - kLo) (B, (u, v, 1)) (ρ.sub 0)
        have hL0_u : resL₀.1.IsUnitNormalized :=
          sweepLowerStepsFL_unit p kLo _ (B₀, (u₀, v₀, 1)) RoundEnv.zero hB₀_u
        obtain ⟨hDU_ps, hDU_pert⟩ :=
          stepElemUpp2DiagAndUpperFL_spec hμ0 hμ1 (hρ.sub 1) hp1
            hL0_u0 hL0_v0 hL0_u1 hL0_nn hL0_u hL_ps hLs1 hLs2 hLs3
        refine ⟨hDU_ps, ?_⟩
        rw [show kLo + (kHi + 1 - kLo) = kHi + 1 by omega] at hL_Lf hL_pert
        dsimp only at hL_Lf hL_D hL_U hL_pert
        obtain ⟨hsplit1, hsplit2⟩ :=
          sweepLowerStepsFL_split_eqs p hp1 u v resL.2.1 resL.2.2.1 resL.2.2.2 hL_Lf hL_D hL_U
        have hcn_hi : (rangeProdDesc (kHi + 1) n resL.1.lowerFactor).IsTotallyNonnegRect :=
          isTotallyNonnegRect_rangeProdDesc fun _ hk' _ ↦
            lowerFactor_isTotallyNonnegRect (hL_ps.isNonneg hL0_nn) (by omega)
        have hcn_mid :
            (elemUpp2 n p u v 1 * rangeProdDesc kLo (kHi + 1) B.lowerFactor).IsTotallyNonnegRect :=
          (isTotallyNonnegRect_elemUpp2 n p hu hv zero_le_one).mul
            (isTotallyNonnegRect_rangeProdDesc fun _ hk' _ ↦
              lowerFactor_isTotallyNonnegRect hB (by omega))
        have hcn_tail :
            (rangeProdDesc 1 kLo B.lowerFactor * B.diagFactor *
              rangeProdAsc 1 m B.upperFactor).IsTotallyNonnegRect :=
          ((isTotallyNonnegRect_rangeProdDesc fun _ hk' _ ↦
              lowerFactor_isTotallyNonnegRect hB hk').mul
            (isTotallyNonnegRect_rectDiagMatrix fun _ ↦ hB.2 _ _)).mul
            (isTotallyNonnegRect_rangeProdAsc fun _ hl' _ ↦
              upperFactor_isTotallyNonnegRect hB hl')
        have h2 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hcn_hi.mul hcn_mid) hcn_tail
          (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcn_hi hcn_mid
            (refl_step μ (rangeProdDesc (kHi + 1) n resL.1.lowerFactor)) hL_pert)
          (refl_step μ _)
        rw [Nat.zero_add, Nat.add_zero, hsplit1, hsplit2] at h2
        exact (h2.trans_stepRelBound hμ0 hμ1 hDU_pert).mono
          (stepRelBound_mono_left (by dsimp [kLo, kHi]; omega) hμ0 hμ1)
  exact ⟨h0_nn, h0_u, h0_eval, hps_res.1, hps_res.1.isNonneg h0_nn, hps_res.2⟩

/-- Compound-minor perturbation bound for `leftMulElemUppBDFL` propagating input approximations on
`u`, `v`, and `B.eval`. -/
theorem leftMulElemUppBDFL_mul_pert {n m : ℕ} (p : ℕ) {ku kv kB : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u v : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsu : PosScale u₀ u) (hpsv : PosScale v₀ v) (hpsB : BDRep.PosScaled B₀ B)
    (hru : RelApprox ku μ u₀ u) (hrv : RelApprox kv μ v₀ v)
    (hrB : HasRelMinorPerturb (stepRelBound kB μ) B₀.eval B.eval) :
    HasRelMinorPerturb (stepRelBound (ku + kv + kB + 60 * (m + 1)) μ)
      (elemUpp n p u₀ v₀ * B₀.eval) (leftMulElemUppBDFL p u v B ρ).eval := by
  have hE : HasRelMinorPerturb (stepRelBound (ku + kv) μ) (elemUpp n p u₀ v₀) (elemUpp n p u v) :=
    hasRelMinorPerturb_elemUpp_rel n p hμ0 hμ1
      (relApprox_mono (by omega) hμ0 hμ1 hru) (relApprox_mono (by omega) hμ0 hμ1 hrv)
  have h_in := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (isTotallyNonnegRect_elemUpp n p hu₀ hv₀) (B₀.isTotallyNonnegRect hB₀) hE hrB
  obtain ⟨_, _, _, _, _, h_out⟩ :=
    leftMulElemUppBDFL_spec p hμ0 hμ1 hρ hu₀ hv₀ hB₀ hB₀_u hpsu hpsv hpsB
  exact h_in.trans_stepRelBound hμ0 hμ1 h_out

private lemma sweepUpperStepsFL_entry_eq {n m : ℕ} (p : ℕ) (i : Fin n) (j : Fin m) :
    ∀ lStart d (acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) ρ,
      1 ≤ lStart → ((i : ℕ) < p ∨ (j : ℕ) = 0) →
      (sweepUpperStepsFL p lStart d acc ρ).1.gBar i j = acc.1.gBar i j ∧
        (sweepUpperStepsFL p lStart d acc ρ).1.g i j = acc.1.g i j
  | _, 0, _, _, _, _ => ⟨rfl, rfl⟩
  | lStart, d + 1, acc, ρ, hl, hij => by
    obtain ⟨h1, h2⟩ := sweepUpperStepsFL_entry_eq p i j (lStart + 1) d
      (stepElemUpp2UpperFL p lStart acc.2 acc.1 (ρ.sub 0)) (ρ.sub 1) (by omega) hij
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;>
    · dsimp [stepElemUpp2UpperFL]; split_ifs <;> first | rfl | omega

/-- Rows strictly above `p` (`(i : ℕ) < p`) of `B` are completely unchanged by
`leftMulElemUppBDFL p u v B ρ`. -/
theorem leftMulElemUppBDFL_row_eq_of_lt {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) {i : Fin n} (hi : (i : ℕ) < p) (j : Fin m) :
    (leftMulElemUppBDFL p u v B ρ).gBar i j = B.gBar i j ∧
      (leftMulElemUppBDFL p u v B ρ).g i j = B.g i j := by
  dsimp [leftMulElemUppBDFL]; split_ifs with hnp hp_last
  · exact ⟨rfl, rfl⟩
  · simp [BDRep.scaleLastRowFL_gBar, BDRep.scaleLastRowFL_g_apply,
      show ¬ ((i : ℕ) + 1 = n) by omega]
  · obtain ⟨hL1, hL2⟩ := sweepLowerStepsFL_row_eq_of_lt hi j
      (min (n - 1) (p + 2) + 1 - max 1 (p + 1 - m)) (B, (u, v, 1)) (ρ.sub 0)
    dsimp [stepElemUpp2DiagAndUpperFL]; split_ifs with hmp hm1
    · exact ⟨hL1, hL2⟩
    · exact ⟨hL1, by dsimp; rw [ite_eq_right (by omega)]; exact hL2⟩
    · obtain ⟨hU1, hU2⟩ :=
        sweepUpperStepsFL_entry_eq p i j 1 (m - 1 - p) _ ((ρ.sub 1).sub 1) le_rfl (Or.inl hi)
      refine ⟨hU1.trans hL1, hU2.trans ?_⟩
      dsimp [stepDiagBDFL]; split_ifs <;> first | exact hL2 | omega

/-- Previously reduced `{1, 0}` pairs in the first column (`(j : ℕ) = 0`, `1 ≤ (i : ℕ)`) are
preserved by `leftMulElemUppBDFL p u v B ρ` for every `p, u, v, ρ`. -/
theorem leftMulElemUppBDFL_firstCol_subdiag {n m : ℕ} (p : ℕ) (u v : ℝ) {B : BDRep n m ℝ}
    (ρ : RoundEnv)
    (hcol : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) (hi : 1 ≤ (i : ℕ)) :
    (leftMulElemUppBDFL p u v B ρ).gBar i j = 1 ∧ (leftMulElemUppBDFL p u v B ρ).g i j = 0 := by
  dsimp [leftMulElemUppBDFL]; split_ifs with hnp hp_last
  · exact hcol i j hj hi
  · obtain ⟨hc1, hc2⟩ := hcol i j hj hi
    refine ⟨by rw [BDRep.scaleLastRowFL_gBar]; exact hc1, ?_⟩
    rw [BDRep.scaleLastRowFL_g_apply]; split_ifs <;> simp [flMul_def, hc2]
  · have hL_inv := sweepLowerStepsFL_firstCol_subdiag (p := p) (le_max_left 1 (p + 1 - m))
      (min (n - 1) (p + 2) + 1 - max 1 (p + 1 - m)) (B, (u, v, 1)) (ρ.sub 0) hcol
    dsimp [stepElemUpp2DiagAndUpperFL]; split_ifs with hmp hm1
    · exact hL_inv i j hj hi
    · refine ⟨(hL_inv i j hj hi).1, ?_⟩
      dsimp; rw [ite_eq_right (by omega)]; exact (hL_inv i j hj hi).2
    · obtain ⟨hU1, hU2⟩ :=
        sweepUpperStepsFL_entry_eq p i j 1 (m - 1 - p) _ ((ρ.sub 1).sub 1) le_rfl (Or.inr hj)
      refine ⟨hU1.trans (hL_inv i j hj hi).1, hU2.trans ?_⟩
      dsimp [stepDiagBDFL]; rw [ite_eq_right (by omega)]; exact (hL_inv i j hj hi).2

/-- First-column `gBar` entries at rows `(i : ℕ) ≤ p` are preserved by
`leftMulElemUppBDFL p u v B ρ`. -/
theorem leftMulElemUppBDFL_firstCol_gBar_eq_of_le {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) {i : Fin n} (hi : (i : ℕ) ≤ p) {j : Fin m} (hj : (j : ℕ) = 0) :
    (leftMulElemUppBDFL p u v B ρ).gBar i j = B.gBar i j := by
  dsimp [leftMulElemUppBDFL]; split_ifs
  · rfl
  · exact BDRep.scaleLastRowFL_gBar B u (ρ.sub 0) ▸ rfl
  · have hL1 := sweepLowerStepsFL_firstCol_gBar_eq_of_le (kLo := max 1 (p + 1 - m)) hi j
      (min (n - 1) (p + 2) + 1 - max 1 (p + 1 - m)) (B, (u, v, 1)) (ρ.sub 0)
    dsimp [stepElemUpp2DiagAndUpperFL]; split_ifs
    · exact hL1
    · exact hL1
    · exact (sweepUpperStepsFL_entry_eq p i j 1 (m - 1 - p) _ ((ρ.sub 1).sub 1) le_rfl
        (Or.inr hj)).1.trans hL1

/-- If all first-column `gBar` entries at rows `p + 2 ≤ (i : ℕ)` equal `1`, then under
`ρ.BoundedBy μ` (`μ < 1`), `leftMulElemUppBDFL p 0 1 B ρ` sets all first-column `gBar` entries
at rows `p + 1 ≤ (i : ℕ)` to `1`. -/
theorem leftMulElemUppBDFL_zero_one_firstCol_tail {n m : ℕ} (p : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {B : BDRep n m ℝ}
    (htail : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → p + 2 ≤ (i : ℕ) → B.gBar i j = 1)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) (hi : p + 1 ≤ (i : ℕ)) :
    (leftMulElemUppBDFL p 0 1 B ρ).gBar i j = 1 := by
  dsimp [leftMulElemUppBDFL]; split_ifs with hnp hp_last
  · exfalso; have := i.2; omega
  · exfalso; have := i.2; omega
  · let kLo := max 1 (p + 1 - m); let kHi := min (n - 1) (p + 2)
    have hL1 := sweepLowerStepsFL_zero_one_firstCol_tail (n := n) (m := m) (p := p) (kLo := kLo)
      hμ1 (kHi + 1 - kLo) (B, (0, 1, 1)) (ρ.sub 0) (hρ.sub 0)
      (by dsimp [kLo]; omega) (by dsimp [kLo, kHi]; omega)
      (fun u v hv hu ↦ by
        have hkgt : ¬ (kLo + (kHi + 1 - kLo) ≤ p + 1) := by dsimp [kLo, kHi]; omega
        rw [ite_eq_right hkgt] at hu; exact htail u v hv hu)
      (fun _ ↦ ⟨rfl, zero_lt_one, zero_lt_one⟩) i j hj hi
    dsimp [stepElemUpp2DiagAndUpperFL]; split_ifs
    · exact hL1
    · exact hL1
    · exact (sweepUpperStepsFL_entry_eq p i j 1 (m - 1 - p) _ ((ρ.sub 1).sub 1) le_rfl
        (Or.inr hj)).1.trans hL1

end LeftMulElemUppFL

end
end Papers.arxiv_2510_10502
