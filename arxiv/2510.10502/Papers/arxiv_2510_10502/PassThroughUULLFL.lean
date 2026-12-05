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

public import Papers.arxiv_2510_10502.UpperUpdateFL

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floating-Point Passing-Through (UU and LL) Sweeps

This module formalizes the floating-point counterparts of the upper-past-upper and lower-past-lower
passing-through sweeps (`passThroughUUZFL`, `passThroughUUFL`, `passThroughLLFL`) for Rong Huang
and Jungong Xue (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.passThroughUUZFL`, `Papers.arxiv_2510_10502.passThroughUUFL`,
  `Papers.arxiv_2510_10502.passThroughLLFL`: floating-point UU/LL sweeps preserving `{0, 1}`
  normalization, `[b, n)` tail support, positive scaling, and linear $O((b - a)\mu)$ backward-error
  compound-minor bounds.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{pt1}`, lines 420–456).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset
open FloatingPoint (flAdd flMul flAdd_def flMul_def)

noncomputable section

private lemma mul_zero_or_one_uu {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma zero_le_unit_uu {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a := by
  rcases ha with rfl | rfl; exacts [le_rfl, zero_le_one]

private def flMulUnitPert (a b δ : ℝ) : ℝ :=
  if a = 0 ∨ b = 0 ∨ a = 1 ∨ b = 1 then 0 else δ

private lemma flMulUnit_eq_mul_pert (a b δ : ℝ) :
    flMulUnit a b δ = a * b * (1 + flMulUnitPert a b δ) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0; simp [flMulUnitPert]
  by_cases hb0 : b = 0
  · subst hb0; simp [flMulUnitPert]
  by_cases ha1 : a = 1
  · subst ha1; simp [flMulUnitPert]
  by_cases hb1 : b = 1
  · subst hb1; simp [flMulUnitPert]
  simp [flMulUnit_def, flMulUnitPert, flMul_def, ha0, hb0, ha1, hb1]

private lemma abs_flMulUnitPert_le {a b δ μ : ℝ} (hμ0 : 0 ≤ μ) (hδ : |δ| ≤ μ) :
    |flMulUnitPert a b δ| ≤ μ := by
  classical dsimp [flMulUnitPert]; split_ifs
  · rwa [abs_zero]
  · exact hδ

private lemma biupp_trunc (m a b : ℕ) (yBar y : ℕ → ℝ) :
    biupp m a b yBar y = biupp m a b yBar (fun p ↦ if p + 1 < m then y p else 0) := by
  refine biupp_congr_active (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
  split_ifs <;> simp

private lemma relApprox_trunc {k : ℕ} {μ : ℝ} {x x' : ℕ → ℝ} (m : ℕ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (h : ∀ p, p + 1 < m → RelApprox k μ (x p) (x' p)) (p : ℕ) :
    RelApprox k μ (if p + 1 < m then x p else 0) (if p + 1 < m then x' p else 0) := by
  split_ifs with hp
  · exact h p hp
  · exact relApprox_mono (Nat.zero_le k) hμ0 hμ1 (relApprox_refl μ 0)

/-! ### Floating-point `passThroughUUFL` and `passThroughLLFL` -/

section PassThroughUULLFL

private lemma passThroughUUZ_zero_eq (m a : ℕ) (yBar y xBar x : ℕ → ℝ) :
    passThroughUUZ m a yBar y xBar x 0 = yBar a * (if a + 1 < m then x a else 0) := by rfl

private lemma passThroughUUZ_succ_eq (m a : ℕ) (yBar y xBar x : ℕ → ℝ) (k : ℕ) :
    passThroughUUZ m a yBar y xBar x (k + 1) =
      let i := a + k; let zi := passThroughUUZ m a yBar y xBar x k
      let xi1 := if i + 2 < m then x (i + 1) else 0; let w := zi + xBar (i + 1) * y i
      if w ≠ 0 then xi1 * yBar (i + 1) * zi / w else xi1 * yBar (i + 1) := by rfl

private lemma passThroughUU_mk_eq (m a : ℕ) (yBar y xBar x : ℕ → ℝ) :
    passThroughUU m a yBar y xBar x =
      ⟨(passThroughUU m a yBar y xBar x).xBar, (passThroughUU m a yBar y xBar x).x,
       (passThroughUU m a yBar y xBar x).yBar, (passThroughUU m a yBar y xBar x).y⟩ := by rfl

private lemma passThroughUU_xBar_eq (m a : ℕ) (yBar y xBar x : ℕ → ℝ) (p : ℕ) :
    (passThroughUU m a yBar y xBar x).xBar p =
      if a ≤ p ∧ p < m then if p = a then xBar a * yBar a else
        let w := passThroughUUZ m a yBar y xBar x (p - 1 - a) + xBar p * y (p - 1)
        if w ≠ 0 then xBar p * yBar p else if y (p - 1) ≠ 0 then 0 else xBar p * yBar p
      else 1 := by rfl

private lemma passThroughUU_x_eq (m a : ℕ) (yBar y xBar x : ℕ → ℝ) (p : ℕ) :
    (passThroughUU m a yBar y xBar x).x p =
      if a ≤ p ∧ p + 1 < m then
        let w := passThroughUUZ m a yBar y xBar x (p - a) + xBar (p + 1) * y p
        if w ≠ 0 then w else if y p ≠ 0 then 1 else 0
      else 0 := by rfl

private lemma passThroughUU_yBar_eq (m a : ℕ) (yBar y xBar x : ℕ → ℝ) (p : ℕ) :
    (passThroughUU m a yBar y xBar x).yBar p =
      if a + 1 ≤ p ∧ p < m then
        let w := passThroughUUZ m a yBar y xBar x (p - 1 - a) + xBar p * y (p - 1)
        if w ≠ 0 then 1 else if y (p - 1) ≠ 0 then 0 else 1
      else 1 := by rfl

private lemma passThroughUU_y_eq (m a : ℕ) (yBar y xBar x : ℕ → ℝ) (p : ℕ) :
    (passThroughUU m a yBar y xBar x).y p =
      if a + 1 ≤ p ∧ p + 1 < m then
        let w := passThroughUUZ m a yBar y xBar x (p - 1 - a) + xBar p * y (p - 1)
        if w ≠ 0 then x p * y (p - 1) / w else if y (p - 1) ≠ 0 then x p * y (p - 1) else 0
      else 0 := by rfl

/-- Floating-point scalar recurrence `passThroughUUZFL` mirroring `passThroughUUZ`. -/
def passThroughUUZFL (m a : ℕ) (yBar y xBar x : ℕ → ℝ) (ρ : RoundEnv) : ℕ → ℝ
  | 0 => flMulUnit (yBar a) (if a + 1 < m then x a else 0) ((ρ.sub 0).pert 0)
  | k + 1 =>
    let i := a + k
    let zi := passThroughUUZFL m a yBar y xBar x ρ k
    let ρk := ρ.sub (k + 1)
    let w := flAdd zi (flMulUnit (xBar (i + 1)) (y i) (ρk.pert 0)) (ρk.pert 1)
    let xi1 := if i + 2 < m then x (i + 1) else 0
    let xyb := flMulUnit xi1 (yBar (i + 1)) (ρk.pert 2)
    if w ≠ 0 then flDiv (flMul xyb zi (ρk.pert 3)) w (ρk.pert 4) else xyb

private def passThroughUUWFL (m a : ℕ) (yBar y xBar x : ℕ → ℝ) (ρ : RoundEnv) (k : ℕ) : ℝ :=
  let i := a + k; let ρk := ρ.sub (k + 1)
  flAdd (passThroughUUZFL m a yBar y xBar x ρ k)
    (flMulUnit (xBar (i + 1)) (y i) (ρk.pert 0)) (ρk.pert 1)

/-- Floating-point upper-past-upper passing-through starting at index `a`. -/
def passThroughUUFL (m a : ℕ) (yBar y xBar x : ℕ → ℝ) (ρ : RoundEnv) : PassThroughUUOut ℝ where
  xBar p := if a ≤ p ∧ p < m then
      if p = a then flMulUnit (xBar a) (yBar a) ((ρ.sub 0).pert 1)
      else
        let ρk := ρ.sub (p - 1 - a + 1)
        let w := passThroughUUWFL m a yBar y xBar x ρ (p - 1 - a)
        let xyb := flMulUnit (xBar p) (yBar p) (ρk.pert 5)
        if w ≠ 0 then xyb else if y (p - 1) ≠ 0 then 0 else xyb
    else 1
  x p := if a ≤ p ∧ p + 1 < m then
      let w := passThroughUUWFL m a yBar y xBar x ρ (p - a)
      if w ≠ 0 then w else if y p ≠ 0 then 1 else 0
    else 0
  yBar p := if a + 1 ≤ p ∧ p < m then
      let w := passThroughUUWFL m a yBar y xBar x ρ (p - 1 - a)
      if w ≠ 0 then 1 else if y (p - 1) ≠ 0 then 0 else 1
    else 1
  y p := if a + 1 ≤ p ∧ p + 1 < m then
      let ρk := ρ.sub (p - 1 - a + 1)
      let w := passThroughUUWFL m a yBar y xBar x ρ (p - 1 - a)
      let xy := flMul (x p) (y (p - 1)) (ρk.pert 6)
      if w ≠ 0 then flDiv xy w (ρk.pert 7) else if y (p - 1) ≠ 0 then xy else 0
    else 0

private lemma passThroughUUZFL_zero (m a : ℕ) (yBar y xBar x : ℕ → ℝ) :
    ∀ k, passThroughUUZFL m a yBar y xBar x RoundEnv.zero k = passThroughUUZ m a yBar y xBar x k
  | 0 => by dsimp [passThroughUUZFL]; rw [passThroughUUZ_zero_eq]; simp
  | k + 1 => by
    dsimp [passThroughUUZFL]; rw [passThroughUUZ_succ_eq]
    simp only [passThroughUUZFL_zero m a yBar y xBar x k, RoundEnv.sub_zero, RoundEnv.zero_pert,
      flMulUnit_zero_pert, flAdd_zero_pert, flMul_zero_pert, flDiv_zero_pert]

@[simp] theorem passThroughUUFL_zero (m a : ℕ) (yBar y xBar x : ℕ → ℝ) :
    passThroughUUFL m a yBar y xBar x RoundEnv.zero = passThroughUU m a yBar y xBar x := by
  have hw : ∀ k, passThroughUUWFL m a yBar y xBar x RoundEnv.zero k =
      passThroughUUZ m a yBar y xBar x k + xBar (a + k + 1) * y (a + k) := fun k ↦ by
    simp [passThroughUUWFL, passThroughUUZFL_zero]
  dsimp [passThroughUUFL]; rw [passThroughUU_mk_eq]; congr 1 <;> ext p
  · rw [passThroughUU_xBar_eq]; by_cases h1 : a ≤ p ∧ p < m
    · rw [ite_eq_left h1, ite_eq_left h1]; by_cases hpa : p = a
      · rw [ite_eq_left hpa, ite_eq_left hpa, RoundEnv.sub_zero, RoundEnv.zero_pert,
          flMulUnit_zero_pert]
      · rw [ite_eq_right hpa, ite_eq_right hpa, RoundEnv.sub_zero, RoundEnv.zero_pert,
          flMulUnit_zero_pert, hw, show a + (p - 1 - a) = p - 1 by omega,
          show p - 1 + 1 = p by omega]
    · rw [ite_eq_right h1, ite_eq_right h1]
  · rw [passThroughUU_x_eq]; by_cases h1 : a ≤ p ∧ p + 1 < m
    · rw [ite_eq_left h1, ite_eq_left h1, hw, show a + (p - a) = p by omega]
    · rw [ite_eq_right h1, ite_eq_right h1]
  · rw [passThroughUU_yBar_eq]; by_cases h1 : a + 1 ≤ p ∧ p < m
    · rw [ite_eq_left h1, ite_eq_left h1, hw, show a + (p - 1 - a) = p - 1 by omega,
        show p - 1 + 1 = p by omega]
    · rw [ite_eq_right h1, ite_eq_right h1]
  · rw [passThroughUU_y_eq]; by_cases h1 : a + 1 ≤ p ∧ p + 1 < m
    · rw [ite_eq_left h1, ite_eq_left h1]
      simp only [RoundEnv.sub_zero, RoundEnv.zero_pert, flMul_zero_pert, flDiv_zero_pert, hw,
        show a + (p - 1 - a) = p - 1 by omega, show p - 1 + 1 = p by omega]
    · rw [ite_eq_right h1, ite_eq_right h1]

theorem passThroughUUFL_unit_of_unit (m a : ℕ) (yBar y xBar x : ℕ → ℝ)
    (hy : ∀ q, yBar q = 0 ∨ yBar q = 1) (hx : ∀ q, xBar q = 0 ∨ xBar q = 1) (ρ : RoundEnv) :
    let out := passThroughUUFL m a yBar y xBar x ρ
    (∀ q, out.xBar q = 0 ∨ out.xBar q = 1) ∧ (∀ q, out.yBar q = 0 ∨ out.yBar q = 1) := by
  refine ⟨fun q ↦ ?_, fun q ↦ by dsimp [passThroughUUFL]; split_ifs <;> simp⟩
  dsimp [passThroughUUFL]; split_ifs
  exacts [by rw [flMulUnit_of_unit (hx a) (hy a)]; exact mul_zero_or_one_uu (hx a) (hy a),
    by rw [flMulUnit_of_unit (hx q) (hy q)]; exact mul_zero_or_one_uu (hx q) (hy q), Or.inl rfl,
    by rw [flMulUnit_of_unit (hx q) (hy q)]; exact mul_zero_or_one_uu (hx q) (hy q), Or.inr rfl]

private lemma passThroughUUZFL_posScale {m a : ℕ} {μ : ℝ} {ρ : RoundEnv} (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {yBar₀ y₀ xBar₀ x₀ yBar y xBar x : ℕ → ℝ}
    (hyBar₀ : ∀ p, a ≤ p → p < m → 0 ≤ yBar₀ p) (hy₀ : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y₀ p)
    (hxBar₀ : ∀ p, a ≤ p → p < m → 0 ≤ xBar₀ p) (hx₀ : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x₀ p)
    (hyBar_eq : ∀ p, a ≤ p → p < m → yBar p = yBar₀ p)
    (hxBar_eq : ∀ p, a ≤ p → p < m → xBar p = xBar₀ p)
    (hpy : ∀ p, a ≤ p → p + 1 < m → PosScale (y₀ p) (y p))
    (hpx : ∀ p, a ≤ p → p + 1 < m → PosScale (x₀ p) (x p)) :
    ∀ k, a + k < m →
      PosScale (passThroughUUZ m a yBar₀ y₀ xBar₀ x₀ k) (passThroughUUZFL m a yBar y xBar x ρ k)
  | 0, h0 => by
    dsimp [passThroughUUZFL]; rw [passThroughUUZ_zero_eq, hyBar_eq a le_rfl h0]
    refine (PosScale.refl _).flMulUnit hμ0 hμ1 ?_ ((hρ.sub 0).apply 0)
    by_cases h1 : a + 1 < m
    · rw [ite_eq_left h1, ite_eq_left h1]; exact hpx a le_rfl h1
    · rw [ite_eq_right h1, ite_eq_right h1]; exact .refl 0
  | k + 1, hk => by
    have hz := passThroughUUZFL_posScale hμ0 hμ1 hρ hyBar₀ hy₀ hxBar₀ hx₀
      hyBar_eq hxBar_eq hpy hpx k (by omega)
    have hp1 : PosScale (xBar₀ (a + k + 1) * y₀ (a + k))
        (flMulUnit (xBar (a + k + 1)) (y (a + k)) ((ρ.sub (k + 1)).pert 0)) := by
      rw [hxBar_eq (a + k + 1) (by omega) hk]
      exact (PosScale.refl _).flMulUnit hμ0 hμ1 (hpy (a + k) (by omega) hk)
        ((hρ.sub (k + 1)).apply 0)
    have hw := PosScale.flAdd (passThroughUUZ_nonneg m a hyBar₀ hy₀ hxBar₀ hx₀ k (by omega))
      (mul_nonneg (hxBar₀ (a + k + 1) (by omega) hk) (hy₀ (a + k) (by omega) hk))
      hz hp1 ((hρ.sub (k + 1)).apply 1) hμ1
    have hxi1 : PosScale (if a + k + 2 < m then x₀ (a + k + 1) else 0)
        (if a + k + 2 < m then x (a + k + 1) else 0) := by
      split_ifs with h2; exacts [hpx (a + k + 1) (by omega) h2, .refl 0]
    have hxyb : PosScale ((if a + k + 2 < m then x₀ (a + k + 1) else 0) * yBar₀ (a + k + 1))
        (flMulUnit (if a + k + 2 < m then x (a + k + 1) else 0) (yBar (a + k + 1))
          ((ρ.sub (k + 1)).pert 2)) := by
      rw [hyBar_eq (a + k + 1) (by omega) hk]
      exact hxi1.flMulUnit hμ0 hμ1 (.refl _) ((hρ.sub (k + 1)).apply 2)
    dsimp [passThroughUUZFL]; rw [passThroughUUZ_succ_eq]
    exact PosScale.ite hw.ne_zero_iff
      ((hxyb.flMul hz ((hρ.sub (k + 1)).apply 3) hμ1).flDiv hw ((hρ.sub (k + 1)).apply 4) hμ1)
      hxyb

private lemma passThroughUUFL_backward_pert {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) {μ : ℝ}
    {ρ : RoundEnv} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {yBar y xBar x : ℕ → ℝ}
    (hyBar : ∀ p, a ≤ p → p < m → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y p)
    (hxBar : ∀ p, a ≤ p → p < m → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x p)
    (hyBar_u : ∀ p, a ≤ p → p < m → yBar p = 0 ∨ yBar p = 1)
    (hxBar_u : ∀ p, a ≤ p → p < m → xBar p = 0 ∨ xBar p = 1)
    (hy_tail : ∀ p, b ≤ p → p < m → yBar p = 1 ∧ (p + 1 < m → y p = 0))
    (hx_tail : ∀ p, b ≤ p → p < m → xBar p = 1 ∧ (p + 1 < m → x p = 0)) :
    HasRelMinorPerturb (stepRelBound (14 * (b - a)) μ)
      (biupp m a b yBar y * biupp m a b xBar x)
      (biupp m a b (passThroughUUFL m a yBar y xBar x ρ).xBar
          (passThroughUUFL m a yBar y xBar x ρ).x *
        biupp m (a + 1) b (passThroughUUFL m a yBar y xBar x ρ).yBar
          (passThroughUUFL m a yBar y xBar x ρ).y) := by
  let zHat := passThroughUUZFL m a yBar y xBar x ρ
  let wHat := passThroughUUWFL m a yBar y xBar x ρ
  let yT : ℕ → ℝ := fun p ↦ if a ≤ p then
    y p * (1 + flMulUnitPert (xBar (p + 1)) (y p) ((ρ.sub (p - a + 1)).pert 0)) else y p
  let wT : ℕ → ℝ := fun k ↦ zHat k + xBar (a + k + 1) * yT (a + k)
  let xT : ℕ → ℝ := fun p ↦ if a = p then
      x a * (1 + flMulUnitPert (yBar a) (if a + 1 < m then x a else 0) ((ρ.sub 0).pert 0))
    else if a + 1 ≤ p then
      let k := p - 1 - a; let ρk := ρ.sub (k + 1)
      let xi1 := if a + k + 2 < m then x (a + k + 1) else 0
      let δ2 := flMulUnitPert xi1 (yBar (a + k + 1)) (ρk.pert 2)
      if wT k ≠ 0 then
        x p * ((1 + δ2) * (1 + ρk.pert 3) * (1 + ρk.pert 4) / (1 + ρk.pert 1))
      else x p * (1 + δ2)
    else x p
  have hpos_pert : ∀ {k j}, 0 < 1 + (ρ.sub k).pert j := fun {k j} ↦ by
    linarith [neg_le_abs ((ρ.sub k).pert j), (hρ.sub k).apply j]
  have hyT_rel : ∀ p, RelApprox 1 μ (y p) (yT p) := fun p ↦ by
    dsimp [yT]; split_ifs
    · exact relApprox_one_round hμ0 hμ1 (abs_flMulUnitPert_le hμ0 ((hρ.sub _).apply 0))
    · exact relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ _)
  have hxT_rel : ∀ p, RelApprox 4 μ (x p) (xT p) := fun p ↦ by
    dsimp [xT]
    by_cases h0 : a = p
    · rw [ite_eq_left h0]; subst h0
      exact relApprox_mono (by decide : 1 ≤ 4) hμ0 hμ1
        (relApprox_one_round hμ0 hμ1 (abs_flMulUnitPert_le hμ0 ((hρ.sub 0).apply 0)))
    · rw [ite_eq_right h0]; by_cases h1 : a + 1 ≤ p
      · rw [ite_eq_left h1]; set k := p - 1 - a; by_cases hw : wT k ≠ 0
        · rw [ite_eq_left hw]
          have r1 := relApprox_one_round (x := (1 : ℝ)) hμ0 hμ1 ((hρ.sub (k + 1)).apply 1)
          have r2 : RelApprox 1 μ (x p) (x p * (1 + flMulUnitPert
              (if a + k + 2 < m then x (a + k + 1) else 0) (yBar (a + k + 1))
              ((ρ.sub (k + 1)).pert 2))) :=
            relApprox_one_round hμ0 hμ1 (abs_flMulUnitPert_le hμ0 ((hρ.sub (k + 1)).apply 2))
          have r3 := relApprox_one_round (x := (1 : ℝ)) hμ0 hμ1 ((hρ.sub (k + 1)).apply 3)
          have r4 := relApprox_one_round (x := (1 : ℝ)) hμ0 hμ1 ((hρ.sub (k + 1)).apply 4)
          have hm := relApprox_div hμ1 (relApprox_mul hμ1 (relApprox_mul hμ1 r2 r3) r4) r1
          convert hm using 1
          · norm_num
          · ring
        · rw [ite_eq_right hw]
          exact relApprox_mono (by decide : 1 ≤ 4) hμ0 hμ1
            (relApprox_one_round hμ0 hμ1 (abs_flMulUnitPert_le hμ0 ((hρ.sub (k + 1)).apply 2)))
      · rw [ite_eq_right h1]; exact relApprox_mono (Nat.zero_le 4) hμ0 hμ1 (relApprox_refl μ _)
  have hyT_p : ∀ k, xBar (a + k + 1) * yT (a + k) =
      flMulUnit (xBar (a + k + 1)) (y (a + k)) ((ρ.sub (k + 1)).pert 0) := fun k ↦ by
    dsimp [yT]; rw [ite_eq_left (Nat.le_add_right a k), Nat.add_sub_cancel_left]
    rw [flMulUnit_eq_mul_pert]; ring
  have hwHat_eq : ∀ k, wHat k = wT k * (1 + (ρ.sub (k + 1)).pert 1) := fun k ↦ by
    dsimp [wHat, passThroughUUWFL, wT, zHat]; rw [flAdd_def, hyT_p]
  have hw_iff : ∀ k, wHat k ≠ 0 ↔ wT k ≠ 0 := fun k ↦ by
    rw [hwHat_eq k, mul_ne_zero_iff, and_iff_left hpos_pert.ne']
  have hw_rel : ∀ k, RelApprox 1 μ (wT k) (wHat k) := fun k ↦ by
    rw [hwHat_eq k]; exact relApprox_one_round hμ0 hμ1 ((hρ.sub (k + 1)).apply 1)
  have hz_eq : ∀ k, passThroughUUZ m a yBar yT xBar xT k = zHat k := by
    intro k; induction k with
    | zero =>
      dsimp [zHat, passThroughUUZFL]; rw [passThroughUUZ_zero_eq, flMulUnit_eq_mul_pert]
      by_cases h1 : a + 1 < m
      · rw [ite_eq_left h1, ite_eq_left h1]; dsimp [xT]
        rw [ite_eq_left (rfl : a = a), ite_eq_left h1]; ring
      · rw [ite_eq_right h1, ite_eq_right h1, mul_zero, zero_mul]
    | succ k ih =>
      dsimp [zHat, passThroughUUZFL]; rw [passThroughUUZ_succ_eq]; dsimp only; rw [ih, hyT_p]
      have hwT_def : zHat k + flMulUnit (xBar (a + k + 1)) (y (a + k)) ((ρ.sub (k + 1)).pert 0) =
          wT k := by dsimp [wT]; rw [hyT_p]
      have hwH_def : flAdd (passThroughUUZFL m a yBar y xBar x ρ k)
          (flMulUnit (xBar (a + k + 1)) (y (a + k)) ((ρ.sub (k + 1)).pert 0))
          ((ρ.sub (k + 1)).pert 1) = wHat k := rfl
      rw [hwT_def, hwH_def]
      by_cases hw : wT k = 0
      · have hwh : ¬ (wHat k ≠ 0) := mt (hw_iff k).mp (not_not.mpr hw)
        rw [ite_eq_right (not_not.mpr hw), ite_eq_right hwh, flMulUnit_eq_mul_pert]
        split_ifs with h2
        · dsimp [xT]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [Nat.add_sub_cancel_left]
          rw [ite_eq_right (not_not.mpr hw), ite_eq_left h2]
          ring
        · simp only [zero_mul]
      · have hwh : wHat k ≠ 0 := (hw_iff k).mpr hw
        rw [ite_eq_left hw, ite_eq_left hwh, flDiv_def, flMul_def, hwHat_eq k,
          flMulUnit_eq_mul_pert]
        split_ifs with h2
        · dsimp [xT]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [Nat.add_sub_cancel_left]
          rw [ite_eq_left hw, ite_eq_left h2]
          have hp1 : 1 + (ρ.sub (k + 1)).pert 1 ≠ 0 := hpos_pert.ne'
          dsimp only [zHat]; field_simp [hp1, hw]
        · simp only [zero_mul, zero_div]
  let outT := passThroughUU m a yBar yT xBar xT
  let outH := passThroughUUFL m a yBar y xBar x ρ
  have hyT_nn : ∀ p, a ≤ p → p + 1 < m → 0 ≤ yT p := fun p h1 h2 ↦
    relApprox_nonneg hμ1 (hy p h1 h2) (hyT_rel p)
  have hxT_nn : ∀ p, a ≤ p → p + 1 < m → 0 ≤ xT p := fun p h1 h2 ↦
    relApprox_nonneg hμ1 (hx p h1 h2) (hxT_rel p)
  have hyT_tail : ∀ p, b ≤ p → p < m → yBar p = 1 ∧ (p + 1 < m → yT p = 0) := fun p hbp hpm ↦
    ⟨(hy_tail p hbp hpm).1, fun hp1 ↦
      (relApprox_eq_zero_iff hμ1 (hyT_rel p)).mpr ((hy_tail p hbp hpm).2 hp1)⟩
  have hxT_tail : ∀ p, b ≤ p → p < m → xBar p = 1 ∧ (p + 1 < m → xT p = 0) := fun p hbp hpm ↦
    ⟨(hx_tail p hbp hpm).1, fun hp1 ↦
      (relApprox_eq_zero_iff hμ1 (hxT_rel p)).mpr ((hx_tail p hbp hpm).2 hp1)⟩
  have houtT_eq := passThroughUU_biupp_support m a b hab hbm hyBar hyT_nn hxBar hxT_nn
    hyT_tail hxT_tail
  obtain ⟨hTxBar_nn, hTx_nn, hTyBar_nn, hTy_nn, _⟩ :=
    passThroughUU_nonneg_and_unit m a hyBar hyT_nn hxBar hxT_nn
  have hyT_nz : ∀ p, yT p ≠ 0 ↔ y p ≠ 0 := fun p ↦ not_congr (relApprox_eq_zero_iff hμ1 (hyT_rel p))
  have h1 : HasRelMinorPerturb (stepRelBound (1 * (b - a)) μ)
      (biupp m a b yBar y) (biupp m a b yBar yT) := by
    rw [biupp_trunc m a b yBar y, biupp_trunc m a b yBar yT]
    have h := hasRelMinorPerturb_biupp m a b (stepRelBound_nonneg 1 hμ0 hμ1)
      (yBar' := yBar) (y' := fun p ↦ if p + 1 < m then yT p else 0)
      (fun p hp1 hp2 ↦ hyBar p hp1 (lt_of_lt_of_le hp2 hbm))
      (fun p hp1 hp2 ↦ by split_ifs with h1; exacts [hy p hp1 h1, le_rfl])
      (fun p hp1 hp2 ↦ relApprox_to_rel_pert hμ1
        (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ (yBar p))))
      (fun p hp1 hp2 ↦
        relApprox_to_rel_pert hμ1 (relApprox_trunc m hμ0 hμ1 (fun q _ ↦ hyT_rel q) p))
    exact h.mono (le_of_eq (show (1 + stepRelBound 1 μ) ^ (min b m - a) - 1 =
      stepRelBound (1 * (b - a)) μ by
      rw [min_eq_left hbm, stepRelBound_def, stepRelBound_def, add_sub_cancel, ← pow_mul]))
  have h2 : HasRelMinorPerturb (stepRelBound (4 * (b - a)) μ)
      (biupp m a b xBar x) (biupp m a b xBar xT) := by
    rw [biupp_trunc m a b xBar x, biupp_trunc m a b xBar xT]
    have h := hasRelMinorPerturb_biupp m a b (stepRelBound_nonneg 4 hμ0 hμ1)
      (yBar' := xBar) (y' := fun p ↦ if p + 1 < m then xT p else 0)
      (fun p hp1 hp2 ↦ hxBar p hp1 (lt_of_lt_of_le hp2 hbm))
      (fun p hp1 hp2 ↦ by split_ifs with h1; exacts [hx p hp1 h1, le_rfl])
      (fun p hp1 hp2 ↦ relApprox_to_rel_pert hμ1
        (relApprox_mono (Nat.zero_le 4) hμ0 hμ1 (relApprox_refl μ (xBar p))))
      (fun p hp1 hp2 ↦
        relApprox_to_rel_pert hμ1 (relApprox_trunc m hμ0 hμ1 (fun q _ ↦ hxT_rel q) p))
    exact h.mono (le_of_eq (show (1 + stepRelBound 4 μ) ^ (min b m - a) - 1 =
      stepRelBound (4 * (b - a)) μ by
      rw [min_eq_left hbm, stepRelBound_def, stepRelBound_def, add_sub_cancel, ← pow_mul]))
  have hcn_y : (biupp m a b yBar y).IsTotallyNonnegRect := by
    rw [biupp_trunc]; exact isTotallyNonnegRect_biupp m a b
      (fun p hp1 hp2 ↦ hyBar p hp1 (lt_of_lt_of_le hp2 hbm))
      (fun p hp1 hp2 ↦ by split_ifs with h; exacts [hy p hp1 h, le_rfl])
  have hcn_x : (biupp m a b xBar x).IsTotallyNonnegRect := by
    rw [biupp_trunc]; exact isTotallyNonnegRect_biupp m a b
      (fun p hp1 hp2 ↦ hxBar p hp1 (lt_of_lt_of_le hp2 hbm))
      (fun p hp1 hp2 ↦ by split_ifs with h; exacts [hx p hp1 h, le_rfl])
  have h12 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcn_y hcn_x h1 h2
  rw [houtT_eq] at h12
  have h3 : HasRelMinorPerturb (stepRelBound (1 * (b - a)) μ)
      (biupp m a b outT.xBar outT.x) (biupp m a b outH.xBar outH.x) := by
    have h := hasRelMinorPerturb_biupp m a b (stepRelBound_nonneg 1 hμ0 hμ1)
      (yBar' := outH.xBar) (y' := outH.x)
      (fun p _ _ ↦ hTxBar_nn p) (fun p _ _ ↦ hTx_nn p)
      (fun p hp1 hp2 ↦ relApprox_to_rel_pert hμ1 (by
        have heq : outH.xBar p = outT.xBar p := by
          have hpm := lt_of_lt_of_le hp2 hbm
          dsimp [outH, outT, passThroughUUFL]; rw [passThroughUU_xBar_eq]
          rw [ite_eq_left (And.intro hp1 hpm), ite_eq_left (And.intro hp1 hpm)]
          by_cases hpa : p = a
          · subst hpa; rw [ite_eq_left (rfl : p = p), ite_eq_left (rfl : p = p)]
            exact flMulUnit_of_unit (hxBar_u p hp1 hpm) (hyBar_u p hp1 hpm) _
          · rw [ite_eq_right hpa, ite_eq_right hpa,
              flMulUnit_of_unit (hxBar_u p hp1 hpm) (hyBar_u p hp1 hpm)]
            have hwp := hw_iff (p - 1 - a); dsimp [wHat, wT] at hwp
            rw [← hz_eq (p - 1 - a), show a + (p - 1 - a) + 1 = p by omega,
              show a + (p - 1 - a) = p - 1 by omega] at hwp
            exact ite2_eq_of_iff hwp (hyT_nz (p - 1)).symm _ 0 _
        rw [heq]; exact relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ _)))
      (fun p hp1 hp2 ↦ relApprox_to_rel_pert hμ1 (by
        by_cases hp1m : p + 1 < m
        · dsimp [outH, outT, passThroughUUFL]; rw [passThroughUU_x_eq]
          rw [ite_eq_left (And.intro hp1 hp1m), ite_eq_left (And.intro hp1 hp1m)]
          have hwp := hw_iff (p - a); have hwr := hw_rel (p - a); dsimp [wHat, wT] at hwp hwr
          rw [← hz_eq (p - a), show a + (p - a) + 1 = p + 1 by omega,
            show a + (p - a) = p by omega] at hwp hwr
          exact relApprox_ite hwp hwr
            (relApprox_ite (hyT_nz p).symm
              (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 1))
              (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 0)))
        · dsimp [outH, outT, passThroughUUFL]; rw [passThroughUU_x_eq]
          have hnot : ¬ (a ≤ p ∧ p + 1 < m) := fun h ↦ hp1m h.2
          rw [ite_eq_right hnot, ite_eq_right hnot]
          exact relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 0)))
    exact h.mono (le_of_eq (show (1 + stepRelBound 1 μ) ^ (min b m - a) - 1 =
      stepRelBound (1 * (b - a)) μ by
      rw [min_eq_left hbm, stepRelBound_def, stepRelBound_def, add_sub_cancel, ← pow_mul]))
  have h4 : HasRelMinorPerturb (stepRelBound (8 * (b - a)) μ)
      (biupp m (a + 1) b outT.yBar outT.y) (biupp m (a + 1) b outH.yBar outH.y) := by
    have h := hasRelMinorPerturb_biupp m (a + 1) b (stepRelBound_nonneg 8 hμ0 hμ1)
      (yBar' := outH.yBar) (y' := outH.y)
      (fun p _ _ ↦ hTyBar_nn p) (fun p _ _ ↦ hTy_nn p)
      (fun p hp1 hp2 ↦ relApprox_to_rel_pert hμ1 (by
        have hpm := lt_of_lt_of_le hp2 hbm
        have heq : outH.yBar p = outT.yBar p := by
          dsimp [outH, outT, passThroughUUFL]; rw [passThroughUU_yBar_eq]
          rw [ite_eq_left (And.intro hp1 hpm), ite_eq_left (And.intro hp1 hpm)]
          have hwp := hw_iff (p - 1 - a); dsimp [wHat, wT] at hwp
          rw [← hz_eq (p - 1 - a), show a + (p - 1 - a) + 1 = p by omega,
            show a + (p - 1 - a) = p - 1 by omega] at hwp
          exact ite2_eq_of_iff hwp (hyT_nz (p - 1)).symm 1 0 1
        rw [heq]; exact relApprox_mono (Nat.zero_le 8) hμ0 hμ1 (relApprox_refl μ _)))
      (fun p hp1 hp2 ↦ relApprox_to_rel_pert hμ1 (by
        by_cases hp1m : p + 1 < m
        · dsimp [outH, outT, passThroughUUFL]; rw [passThroughUU_y_eq]
          rw [ite_eq_left (And.intro hp1 hp1m), ite_eq_left (And.intro hp1 hp1m)]
          have hwp := hw_iff (p - 1 - a); have hwr := hw_rel (p - 1 - a)
          dsimp [wHat, wT] at hwp hwr
          rw [← hz_eq (p - 1 - a), show a + (p - 1 - a) + 1 = p by omega,
            show a + (p - 1 - a) = p - 1 by omega] at hwp hwr
          have hmul : RelApprox 6 μ (xT p * yT (p - 1))
              (flMul (x p) (y (p - 1)) ((ρ.sub (p - 1 - a + 1)).pert 6)) := by
            rw [flMul_def]
            have h5 := relApprox_mul hμ1 (relApprox_symm hμ1 (hxT_rel p))
              (relApprox_symm hμ1 (hyT_rel (p - 1)))
            exact relApprox_trans hμ1 h5
              (relApprox_one_round hμ0 hμ1 ((hρ.sub (p - 1 - a + 1)).apply 6))
          refine relApprox_ite hwp ?_
            (relApprox_ite (hyT_nz (p - 1)).symm
              (relApprox_mono (by decide : 6 ≤ 8) hμ0 hμ1 hmul)
              (relApprox_mono (Nat.zero_le 8) hμ0 hμ1 (relApprox_refl μ 0)))
          rw [flDiv_def]
          exact relApprox_trans hμ1 (relApprox_div hμ1 hmul hwr)
            (relApprox_one_round hμ0 hμ1 ((hρ.sub (p - 1 - a + 1)).apply 7))
        · dsimp [outH, outT, passThroughUUFL]; rw [passThroughUU_y_eq]
          have hnot : ¬ (a + 1 ≤ p ∧ p + 1 < m) := fun h ↦ hp1m h.2
          rw [ite_eq_right hnot, ite_eq_right hnot]
          exact relApprox_mono (Nat.zero_le 8) hμ0 hμ1 (relApprox_refl μ 0)))
    exact h.mono (le_trans (le_of_eq (show (1 + stepRelBound 8 μ) ^ (min b m - (a + 1)) - 1 =
      stepRelBound (8 * (b - (a + 1))) μ by
      rw [min_eq_left hbm, stepRelBound_def, stepRelBound_def, add_sub_cancel, ← pow_mul]))
      (stepRelBound_mono_left (Nat.mul_le_mul_left 8 (by omega)) hμ0 hμ1))
  have h34 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (isTotallyNonnegRect_biupp m a b (fun p _ _ ↦ hTxBar_nn p) (fun p _ _ ↦ hTx_nn p))
    (isTotallyNonnegRect_biupp m (a + 1) b (fun p _ _ ↦ hTyBar_nn p) (fun p _ _ ↦ hTy_nn p)) h3 h4
  exact (h12.trans_stepRelBound hμ0 hμ1 h34).mono
    (stepRelBound_mono_left (by omega) hμ0 hμ1)

theorem passThroughUUFL_spec {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {yBar₀ y₀ xBar₀ x₀ yBar y xBar x : ℕ → ℝ}
    (hyBar₀_u : ∀ q, yBar₀ q = 0 ∨ yBar₀ q = 1) (hxBar₀_u : ∀ q, xBar₀ q = 0 ∨ xBar₀ q = 1)
    (hy₀ : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y₀ p) (hx₀ : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x₀ p)
    (hy₀_tail : ∀ p, b ≤ p → p < m → yBar₀ p = 1 ∧ (p + 1 < m → y₀ p = 0))
    (hx₀_tail : ∀ p, b ≤ p → p < m → xBar₀ p = 1 ∧ (p + 1 < m → x₀ p = 0))
    (hyBar_eq : ∀ p, a ≤ p → p < m → yBar p = yBar₀ p)
    (hxBar_eq : ∀ p, a ≤ p → p < m → xBar p = xBar₀ p)
    (hpy : ∀ p, a ≤ p → p + 1 < m → PosScale (y₀ p) (y p))
    (hpx : ∀ p, a ≤ p → p + 1 < m → PosScale (x₀ p) (x p)) :
    let out₀ := passThroughUUFL m a yBar₀ y₀ xBar₀ x₀ RoundEnv.zero
    let out := passThroughUUFL m a yBar y xBar x ρ
    (∀ q, 0 ≤ out₀.xBar q) ∧ (∀ q, 0 ≤ out₀.x q) ∧ (∀ q, 0 ≤ out₀.yBar q) ∧
      (∀ q, 0 ≤ out₀.y q) ∧ (∀ q, out₀.xBar q = 0 ∨ out₀.xBar q = 1) ∧
      (∀ q, out₀.yBar q = 0 ∨ out₀.yBar q = 1) ∧
      (∀ q, b ≤ q → out₀.xBar q = 1 ∧ out₀.x q = 0 ∧ out₀.yBar q = 1 ∧ out₀.y q = 0) ∧
      (∀ q, out.xBar q = out₀.xBar q) ∧ (∀ q, out.yBar q = out₀.yBar q) ∧
      (∀ q, PosScale (out₀.x q) (out.x q)) ∧ (∀ q, PosScale (out₀.y q) (out.y q)) ∧
      HasRelMinorPerturb (stepRelBound (14 * (b - a)) μ)
        (biupp m a b yBar y * biupp m a b xBar x)
        (biupp m a b out.xBar out.x * biupp m (a + 1) b out.yBar out.y) := by
  intro out₀ out
  have hyBar₀_nn : ∀ p, a ≤ p → p < m → 0 ≤ yBar₀ p := fun p _ _ ↦ zero_le_unit_uu (hyBar₀_u p)
  have hxBar₀_nn : ∀ p, a ≤ p → p < m → 0 ≤ xBar₀ p := fun p _ _ ↦ zero_le_unit_uu (hxBar₀_u p)
  have h0_nn := passThroughUU_nonneg_and_unit m a hyBar₀_nn hy₀ hxBar₀_nn hx₀
  have h0_u := passThroughUUFL_unit_of_unit m a yBar₀ y₀ xBar₀ x₀ hyBar₀_u hxBar₀_u RoundEnv.zero
  have h0_tail := passThroughUU_tail_support m a b hab hyBar₀_nn hy₀ hxBar₀_nn hx₀ hy₀_tail hx₀_tail
  dsimp only [out₀]; rw [passThroughUUFL_zero]
  have hyBar_u' : ∀ p, a ≤ p → p < m → yBar p = 0 ∨ yBar p = 1 := fun p h1 h2 ↦
    hyBar_eq p h1 h2 ▸ hyBar₀_u p
  have hxBar_u' : ∀ p, a ≤ p → p < m → xBar p = 0 ∨ xBar p = 1 := fun p h1 h2 ↦
    hxBar_eq p h1 h2 ▸ hxBar₀_u p
  have hyBar_nn' : ∀ p, a ≤ p → p < m → 0 ≤ yBar p := fun p h1 h2 ↦
    zero_le_unit_uu (hyBar_u' p h1 h2)
  have hxBar_nn' : ∀ p, a ≤ p → p < m → 0 ≤ xBar p := fun p h1 h2 ↦
    zero_le_unit_uu (hxBar_u' p h1 h2)
  have hy_nn' : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y p := fun p h1 h2 ↦
    (hpy p h1 h2).nonneg (hy₀ p h1 h2)
  have hx_nn' : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x p := fun p h1 h2 ↦
    (hpx p h1 h2).nonneg (hx₀ p h1 h2)
  have hy_tail' : ∀ p, b ≤ p → p < m → yBar p = 1 ∧ (p + 1 < m → y p = 0) := fun p hbp hpm ↦
    ⟨(hyBar_eq p (hab.trans hbp) hpm).trans (hy₀_tail p hbp hpm).1, fun hp1 ↦
      (hpy p (hab.trans hbp) hp1).eq_zero_iff.mpr ((hy₀_tail p hbp hpm).2 hp1)⟩
  have hx_tail' : ∀ p, b ≤ p → p < m → xBar p = 1 ∧ (p + 1 < m → x p = 0) := fun p hbp hpm ↦
    ⟨(hxBar_eq p (hab.trans hbp) hpm).trans (hx₀_tail p hbp hpm).1, fun hp1 ↦
      (hpx p (hab.trans hbp) hp1).eq_zero_iff.mpr ((hx₀_tail p hbp hpm).2 hp1)⟩
  have hw_ps : ∀ k, a + k + 1 < m → PosScale
      (passThroughUUZ m a yBar₀ y₀ xBar₀ x₀ k + xBar₀ (a + k + 1) * y₀ (a + k))
      (passThroughUUWFL m a yBar y xBar x ρ k) := fun k hk ↦ by
    have hz := passThroughUUZFL_posScale hμ0 hμ1 hρ hyBar₀_nn hy₀ hxBar₀_nn hx₀ hyBar_eq hxBar_eq
      hpy hpx k (by omega)
    have hp1 : PosScale (xBar₀ (a + k + 1) * y₀ (a + k))
        (flMulUnit (xBar (a + k + 1)) (y (a + k)) ((ρ.sub (k + 1)).pert 0)) := by
      rw [hxBar_eq (a + k + 1) (by omega) hk]
      exact (PosScale.refl _).flMulUnit hμ0 hμ1 (hpy (a + k) (by omega) hk)
        ((hρ.sub (k + 1)).apply 0)
    exact PosScale.flAdd (passThroughUUZ_nonneg m a hyBar₀_nn hy₀ hxBar₀_nn hx₀ k (by omega))
      (mul_nonneg (hxBar₀_nn (a + k + 1) (by omega) hk) (hy₀ (a + k) (by omega) hk))
      hz hp1 ((hρ.sub (k + 1)).apply 1) hμ1
  refine ⟨h0_nn.1, h0_nn.2.1, h0_nn.2.2.1, h0_nn.2.2.2.1, ?_, h0_nn.2.2.2.2,
    fun q hq ↦ ⟨(h0_tail.1 q hq).1, (h0_tail.1 q hq).2, (h0_tail.2 q hq).1, (h0_tail.2 q hq).2⟩,
    fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_,
    passThroughUUFL_backward_pert hab hbm hμ0 hμ1 hρ hyBar_nn' hy_nn' hxBar_nn' hx_nn'
      hyBar_u' hxBar_u' hy_tail' hx_tail'⟩
  · intro q; have h5 := h0_u.1 q; rw [passThroughUUFL_zero] at h5; exact h5
  · dsimp [out, passThroughUUFL]; rw [passThroughUU_xBar_eq]; by_cases h1 : a ≤ q ∧ q < m
    · rw [ite_eq_left h1, ite_eq_left h1]; by_cases hpa : q = a
      · subst hpa
        rw [ite_eq_left (rfl : q = q), ite_eq_left (rfl : q = q), hxBar_eq q h1.1 h1.2,
          hyBar_eq q h1.1 h1.2, flMulUnit_of_unit (hxBar₀_u q) (hyBar₀_u q)]
      · rw [ite_eq_right hpa, ite_eq_right hpa, hxBar_eq q h1.1 h1.2, hyBar_eq q h1.1 h1.2,
          flMulUnit_of_unit (hxBar₀_u q) (hyBar₀_u q)]
        have hwp := hw_ps (q - 1 - a) (by omega)
        rw [show a + (q - 1 - a) = q - 1 by omega, show q - 1 + 1 = q by omega] at hwp
        exact ite2_eq_of_iff hwp.ne_zero_iff
          (hpy (q - 1) (by omega) (by omega)).ne_zero_iff _ 0 _
    · rw [ite_eq_right h1, ite_eq_right h1]
  · dsimp [out, passThroughUUFL]; rw [passThroughUU_yBar_eq]; by_cases h1 : a + 1 ≤ q ∧ q < m
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hwp := hw_ps (q - 1 - a) (by omega)
      rw [show a + (q - 1 - a) = q - 1 by omega, show q - 1 + 1 = q by omega] at hwp
      exact ite2_eq_of_iff hwp.ne_zero_iff
        (hpy (q - 1) (by omega) (by omega)).ne_zero_iff 1 0 1
    · rw [ite_eq_right h1, ite_eq_right h1]
  · dsimp [out, passThroughUUFL]; rw [passThroughUU_x_eq]; by_cases h1 : a ≤ q ∧ q + 1 < m
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hwp := hw_ps (q - a) (by omega)
      rw [show a + (q - a) = q by omega] at hwp
      exact PosScale.ite hwp.ne_zero_iff hwp
        (PosScale.ite (hpy q h1.1 h1.2).ne_zero_iff (.refl 1) (.refl 0))
    · rw [ite_eq_right h1, ite_eq_right h1]; exact .refl 0
  · dsimp [out, passThroughUUFL]; rw [passThroughUU_y_eq]; by_cases h1 : a + 1 ≤ q ∧ q + 1 < m
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hwp := hw_ps (q - 1 - a) (by omega)
      rw [show a + (q - 1 - a) = q - 1 by omega, show q - 1 + 1 = q by omega] at hwp
      have hmul := (hpx q (by omega) h1.2).flMul (hpy (q - 1) (by omega) (by omega))
        ((hρ.sub (q - 1 - a + 1)).apply 6) hμ1
      exact PosScale.ite hwp.ne_zero_iff
        (hmul.flDiv hwp ((hρ.sub (q - 1 - a + 1)).apply 7) hμ1)
        (PosScale.ite (hpy (q - 1) (by omega) (by omega)).ne_zero_iff hmul (.refl 0))
    · rw [ite_eq_right h1, ite_eq_right h1]; exact .refl 0

/-- Floating-point lower-past-lower passing-through via transpose duality. -/
def passThroughLLFL (n a : ℕ) (xBar x yBar y : ℕ → ℝ) (ρ : RoundEnv) : PassThroughUUOut ℝ :=
  passThroughUUFL n a yBar y xBar x ρ

@[simp] theorem passThroughLLFL_zero (n a : ℕ) (xBar x yBar y : ℕ → ℝ) :
    passThroughLLFL n a xBar x yBar y RoundEnv.zero = passThroughLL n a xBar x yBar y :=
  passThroughUUFL_zero n a yBar y xBar x

theorem passThroughLLFL_unit_of_unit (n a : ℕ) (xBar x yBar y : ℕ → ℝ)
    (hx : ∀ q, xBar q = 0 ∨ xBar q = 1) (hy : ∀ q, yBar q = 0 ∨ yBar q = 1) (ρ : RoundEnv) :
    let out := passThroughLLFL n a xBar x yBar y ρ
    (∀ q, out.xBar q = 0 ∨ out.xBar q = 1) ∧ (∀ q, out.yBar q = 0 ∨ out.yBar q = 1) :=
  passThroughUUFL_unit_of_unit n a yBar y xBar x hy hx ρ

theorem passThroughLLFL_spec {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {xBar₀ x₀ yBar₀ y₀ xBar x yBar y : ℕ → ℝ}
    (hxBar₀_u : ∀ q, xBar₀ q = 0 ∨ xBar₀ q = 1) (hyBar₀_u : ∀ q, yBar₀ q = 0 ∨ yBar₀ q = 1)
    (hx₀ : ∀ p, a ≤ p → p + 1 < n → 0 ≤ x₀ p) (hy₀ : ∀ p, a ≤ p → p + 1 < n → 0 ≤ y₀ p)
    (hx₀_tail : ∀ p, b ≤ p → p < n → xBar₀ p = 1 ∧ (p + 1 < n → x₀ p = 0))
    (hy₀_tail : ∀ p, b ≤ p → p < n → yBar₀ p = 1 ∧ (p + 1 < n → y₀ p = 0))
    (hxBar_eq : ∀ p, a ≤ p → p < n → xBar p = xBar₀ p)
    (hyBar_eq : ∀ p, a ≤ p → p < n → yBar p = yBar₀ p)
    (hpx : ∀ p, a ≤ p → p + 1 < n → PosScale (x₀ p) (x p))
    (hpy : ∀ p, a ≤ p → p + 1 < n → PosScale (y₀ p) (y p)) :
    let out₀ := passThroughLLFL n a xBar₀ x₀ yBar₀ y₀ RoundEnv.zero
    let out := passThroughLLFL n a xBar x yBar y ρ
    (∀ q, 0 ≤ out₀.xBar q) ∧ (∀ q, 0 ≤ out₀.x q) ∧ (∀ q, 0 ≤ out₀.yBar q) ∧
      (∀ q, 0 ≤ out₀.y q) ∧ (∀ q, out₀.xBar q = 0 ∨ out₀.xBar q = 1) ∧
      (∀ q, out₀.yBar q = 0 ∨ out₀.yBar q = 1) ∧
      (∀ q, b ≤ q → out₀.xBar q = 1 ∧ out₀.x q = 0 ∧ out₀.yBar q = 1 ∧ out₀.y q = 0) ∧
      (∀ q, out.xBar q = out₀.xBar q) ∧ (∀ q, out.yBar q = out₀.yBar q) ∧
      (∀ q, PosScale (out₀.x q) (out.x q)) ∧ (∀ q, PosScale (out₀.y q) (out.y q)) ∧
      HasRelMinorPerturb (stepRelBound (14 * (b - a)) μ)
        (bilow n a b xBar x * bilow n a b yBar y)
        (bilow n (a + 1) b out.yBar out.y * bilow n a b out.xBar out.x) := by
  have hs := passThroughUUFL_spec hab hbn hμ0 hμ1 hρ hyBar₀_u hxBar₀_u hy₀ hx₀
    hy₀_tail hx₀_tail hyBar_eq hxBar_eq hpy hpx
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rw [← hasRelMinorPerturb_transpose_iff, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_bilow, transpose_bilow, transpose_bilow, transpose_bilow]
  exact hs.2.2.2.2.2.2.2.2.2.2.2

end PassThroughUULLFL

end
end Papers.arxiv_2510_10502
