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

public import Papers.arxiv_2510_10502.LowerUpdateFL

import Mathlib.Tactic.Linarith

/-!
# Floating-Point Range-Indexed and Transpose-Dual Bidiagonal Updates

This module formalizes floating-point range-indexed left bidiagonal updates (`leftMulBiuppBDFL`,
`leftMulBilowBDFL`) and transpose-dual floating-point right elementary and range-indexed updates
(`rightMulElemLowBDFL`, `rightMulElemUppBDFL`, `rightMulBilowBDFL`, `rightMulBiuppBDFL`) on
`BDRep n m ℝ` for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.leftMulBiuppBDFL`,
  `Papers.arxiv_2510_10502.leftMulBilowBDFL`: floating-point range-indexed left bidiagonal
  updates on `BDRep n m ℝ`.
* `Papers.arxiv_2510_10502.rightMulElemLowBDFL`,
  `Papers.arxiv_2510_10502.rightMulElemUppBDFL`,
  `Papers.arxiv_2510_10502.rightMulBilowBDFL`,
  `Papers.arxiv_2510_10502.rightMulBiuppBDFL`: transpose-dual floating-point right bidiagonal
  updates on `BDRep n m ℝ`, preserving unit-normalization, positive scaling, and $O(\mu)$
  compound-minor accuracy.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{lb}`, lines 461–497) and Section 4.3 (`\label{er2}`, lines 853,
  868–878).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

noncomputable section

/-! ### 1. Floating-point range-indexed left updates (`leftMulBiuppBDFL`, `leftMulBilowBDFL`) -/

section LeftRangeFL

private def foldBiuppAuxFL {n m : ℕ} (a : ℕ) (yBar y : ℕ → ℝ) :
    ℕ → BDRep n m ℝ → RoundEnv → BDRep n m ℝ
  | 0, B, _ => B
  | d + 1, B, ρ =>
    leftMulElemUppBDFL (a + d) (yBar (a + d)) (y (a + d))
      (foldBiuppAuxFL a yBar y d B (ρ.sub 0)) (ρ.sub 1)

/-- Floating-point left-multiplication of `B : BDRep n m ℝ` by `biupp n a b yBar y`. -/
def leftMulBiuppBDFL {n m : ℕ} (a b : ℕ) (yBar y : ℕ → ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  foldBiuppAuxFL a yBar y (min b n - a) B ρ

theorem leftMulBiuppBDFL_isUnitNormalized {n m : ℕ} (a b : ℕ) (yBar y : ℕ → ℝ)
    {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (leftMulBiuppBDFL a b yBar y B ρ).IsUnitNormalized := by
  dsimp [leftMulBiuppBDFL]; generalize min b n - a = d
  induction d generalizing ρ with
  | zero => exact hB
  | succ _ ih => exact leftMulElemUppBDFL_isUnitNormalized _ _ _ (ih (ρ.sub 0)) (ρ.sub 1)

private theorem foldBiuppAuxFL_spec {n m : ℕ} (a : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {yBar₀ y₀ yBar y : ℕ → ℝ} {B₀ B : BDRep n m ℝ}
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized) (hpsB : BDRep.PosScaled B₀ B) :
    ∀ d (ρ : RoundEnv), ρ.BoundedBy μ →
      (∀ p, a ≤ p → p < a + d → 0 ≤ yBar₀ p) → (∀ p, a ≤ p → p < a + d → 0 ≤ y₀ p) →
      (∀ p, a ≤ p → p < a + d → PosScale (yBar₀ p) (yBar p)) →
      (∀ p, a ≤ p → p < a + d → PosScale (y₀ p) (y p)) →
      let res₀ := foldBiuppAuxFL a yBar₀ y₀ d B₀ RoundEnv.zero
      let res := foldBiuppAuxFL a yBar y d B ρ
      res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
        res₀.eval = rangeProdDesc a (a + d) (fun p ↦ elemUpp n p (yBar₀ p) (y₀ p)) * B₀.eval ∧
        BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
        HasRelMinorPerturb (stepRelBound (d * (60 * (m + 1))) μ)
          (rangeProdDesc a (a + d) (fun p ↦ elemUpp n p (yBar p) (y p)) * B.eval) res.eval
  | 0, _, _, _, _, _, _ =>
    ⟨hB₀, hB₀_u, by simp [foldBiuppAuxFL], hpsB, hpsB.isNonneg hB₀, by
      dsimp only [foldBiuppAuxFL]
      rw [Nat.zero_mul, Nat.add_zero, rangeProdDesc_of_le le_rfl, Matrix.one_mul]
      exact refl_step μ B.eval⟩
  | d + 1, ρ, hρ, hyB0, hy0, hpsyB, hpsy => by
    obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, hm_pert⟩ :=
      foldBiuppAuxFL_spec a hμ0 hμ1 hB₀ hB₀_u hpsB d (ρ.sub 0) (hρ.sub 0)
        (fun p h1 h2 ↦ hyB0 p h1 (by omega)) (fun p h1 h2 ↦ hy0 p h1 (by omega))
        (fun p h1 h2 ↦ hpsyB p h1 (by omega)) (fun p h1 h2 ↦ hpsy p h1 (by omega))
    have h1 := leftMulElemUppBDFL_spec (a + d) hμ0 hμ1 (hρ.sub 1)
      (hyB0 _ (Nat.le_add_right a d) (by omega)) (hy0 _ (Nat.le_add_right a d) (by omega))
      hm0_nn hm0_u (hpsyB _ (Nat.le_add_right a d) (by omega))
      (hpsy _ (Nat.le_add_right a d) (by omega)) hm_ps
    rcases h1 with ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, hr_nn, hr_pert⟩
    dsimp only [foldBiuppAuxFL]; simp only [RoundEnv.sub_zero]
    refine ⟨hr0_nn, hr0_u, ?_, hr_ps, hr_nn, ?_⟩
    · rw [hr0_ev, hm0_ev, Nat.add_succ, rangeProdDesc_succ_right (Nat.le_add_right a d),
        Matrix.mul_assoc]
    · have hB_nn : B.IsNonneg := hpsB.isNonneg hB₀
      have hcn_el : (elemUpp n (a + d) (yBar (a + d)) (y (a + d))).IsTotallyNonnegRect :=
        isTotallyNonnegRect_elemUpp n (a + d)
          ((hpsyB _ (Nat.le_add_right a d) (by omega)).nonneg
            (hyB0 _ (Nat.le_add_right a d) (by omega)))
          ((hpsy _ (Nat.le_add_right a d) (by omega)).nonneg
            (hy0 _ (Nat.le_add_right a d) (by omega)))
      have hcn_rp :
          (rangeProdDesc a (a + d) (fun p ↦ elemUpp n p (yBar p) (y p)) *
            B.eval).IsTotallyNonnegRect :=
        (isTotallyNonnegRect_rangeProdDesc fun p hp1 hp2 ↦ isTotallyNonnegRect_elemUpp n p
          ((hpsyB p hp1 (by omega)).nonneg (hyB0 p hp1 (by omega)))
          ((hpsy p hp1 (by omega)).nonneg (hy0 p hp1 (by omega)))).mul
          (B.isTotallyNonnegRect hB_nn)
      have hstep := (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcn_el hcn_rp
        (refl_step μ (elemUpp n (a + d) (yBar (a + d)) (y (a + d)))) hm_pert).trans_stepRelBound
          hμ0 hμ1 hr_pert
      rw [show a + (d + 1) = a + d + 1 by omega,
        rangeProdDesc_succ_right (Nat.le_add_right a d), Matrix.mul_assoc]
      exact hstep.mono (stepRelBound_mono_left (le_of_eq (by ring)) hμ0 hμ1)

/-- Full floating-point specification of `leftMulBiuppBDFL`. -/
theorem leftMulBiuppBDFL_spec {n m : ℕ} (a b : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {yBar₀ y₀ yBar y : ℕ → ℝ} {B₀ B : BDRep n m ℝ}
    (hyB₀ : ∀ p, a ≤ p → p < b → 0 ≤ yBar₀ p) (hy₀ : ∀ p, a ≤ p → p < b → 0 ≤ y₀ p)
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsyB : ∀ p, a ≤ p → p < b → PosScale (yBar₀ p) (yBar p))
    (hpsy : ∀ p, a ≤ p → p < b → PosScale (y₀ p) (y p)) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := leftMulBiuppBDFL a b yBar₀ y₀ B₀ RoundEnv.zero
    let res := leftMulBiuppBDFL a b yBar y B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = biupp n a b yBar₀ y₀ * B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound ((min b n - a) * (60 * (m + 1))) μ)
        (biupp n a b yBar y * B.eval) res.eval := by
  have h := foldBiuppAuxFL_spec a hμ0 hμ1 hB₀ hB₀_u hpsB (min b n - a) ρ hρ
    (fun p hp1 hp2 ↦ hyB₀ p hp1 (by omega)) (fun p hp1 hp2 ↦ hy₀ p hp1 (by omega))
    (fun p hp1 hp2 ↦ hpsyB p hp1 (by omega)) (fun p hp1 hp2 ↦ hpsy p hp1 (by omega))
  dsimp only [leftMulBiuppBDFL]
  rcases le_or_gt (min b n) a with hle | _
  · have hsub : min b n - a = 0 := Nat.sub_eq_zero_of_le hle
    rw [hsub] at h ⊢
    rw [← biupp_min_dim, biupp_eq_rangeProdDesc, ← biupp_min_dim, biupp_eq_rangeProdDesc]
    simpa [rangeProdDesc_of_le hle] using h
  · have hadd : a + (min b n - a) = min b n := by omega
    rw [hadd] at h
    rw [← biupp_min_dim, biupp_eq_rangeProdDesc, ← biupp_min_dim, biupp_eq_rangeProdDesc]
    exact h

theorem leftMulBiuppBDFL_row_eq_of_lt {n m : ℕ} (a b : ℕ) (yBar y : ℕ → ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) {i : Fin n} (hi : (i : ℕ) < a) (j : Fin m) :
    (leftMulBiuppBDFL a b yBar y B ρ).gBar i j = B.gBar i j ∧
      (leftMulBiuppBDFL a b yBar y B ρ).g i j = B.g i j := by
  dsimp [leftMulBiuppBDFL]; generalize min b n - a = d
  induction d generalizing ρ with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := leftMulElemUppBDFL_row_eq_of_lt (a + d) (yBar (a + d)) (y (a + d))
      (foldBiuppAuxFL a yBar y d B (ρ.sub 0)) (ρ.sub 1) (i := i) (by omega) j
    exact ⟨h1.trans (ih (ρ.sub 0)).1, h2.trans (ih (ρ.sub 0)).2⟩

theorem leftMulBiuppBDFL_firstCol_subdiag {n m : ℕ} (a b : ℕ) (yBar y : ℕ → ℝ) {B : BDRep n m ℝ}
    (ρ : RoundEnv)
    (hcol : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) (hi : 1 ≤ (i : ℕ)) :
    (leftMulBiuppBDFL a b yBar y B ρ).gBar i j = 1 ∧
      (leftMulBiuppBDFL a b yBar y B ρ).g i j = 0 := by
  dsimp [leftMulBiuppBDFL]; generalize min b n - a = d
  induction d generalizing ρ i j with
  | zero => exact hcol i j hj hi
  | succ d ih =>
    exact leftMulElemUppBDFL_firstCol_subdiag (a + d) (yBar (a + d)) (y (a + d)) (ρ.sub 1)
      (fun r c hc hr ↦ ih (ρ.sub 0) r c hc hr) i j hj hi

theorem leftMulBiuppBDFL_firstCol_gBar_eq_of_le {n m : ℕ} (a b : ℕ) (yBar y : ℕ → ℝ)
    (B : BDRep n m ℝ) (ρ : RoundEnv) {i : Fin n} (hi : (i : ℕ) ≤ a) {j : Fin m}
    (hj : (j : ℕ) = 0) :
    (leftMulBiuppBDFL a b yBar y B ρ).gBar i j = B.gBar i j := by
  dsimp [leftMulBiuppBDFL]; generalize min b n - a = d
  induction d generalizing ρ with
  | zero => rfl
  | succ d ih =>
    exact (leftMulElemUppBDFL_firstCol_gBar_eq_of_le (a + d) (yBar (a + d)) (y (a + d))
      (foldBiuppAuxFL a yBar y d B (ρ.sub 0)) (ρ.sub 1) (by omega) hj).trans (ih (ρ.sub 0))

theorem leftMulBiuppBDFL_zero_one_firstCol_tail {n m : ℕ} (a b : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (hab : a + 1 < min b n) {B : BDRep n m ℝ}
    (htail : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → a + 2 ≤ (i : ℕ) → B.gBar i j = 1)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) (hi : a + 1 ≤ (i : ℕ)) :
    (leftMulBiuppBDFL a b (fun _ ↦ 0) (fun _ ↦ 1) B ρ).gBar i j = 1 := by
  have aux : ∀ d (ρ' : RoundEnv), ρ'.BoundedBy μ → ∀ (r : Fin n) (c : Fin m),
      (c : ℕ) = 0 → a + 1 ≤ (r : ℕ) →
      (foldBiuppAuxFL a (fun _ ↦ 0) (fun _ ↦ 1) (d + 1) B ρ').gBar r c = 1 := by
    intro d; induction d with
    | zero =>
      intro ρ' hρ' r c hc hr
      exact leftMulElemUppBDFL_zero_one_firstCol_tail a hμ1 (hρ'.sub 1) htail r c hc hr
    | succ d ih =>
      intro ρ' hρ' r c hc hr
      set M := foldBiuppAuxFL a (fun _ ↦ 0) (fun _ ↦ 1) (d + 1) B (ρ'.sub 0)
      by_cases hrq : (r : ℕ) ≤ a + (d + 1)
      · exact (leftMulElemUppBDFL_firstCol_gBar_eq_of_le (a + (d + 1)) 0 1 M (ρ'.sub 1)
          hrq hc).trans (ih (ρ'.sub 0) (hρ'.sub 0) r c hc hr)
      · exact leftMulElemUppBDFL_zero_one_firstCol_tail (a + (d + 1)) hμ1 (hρ'.sub 1)
          (fun u v hv hu ↦ ih (ρ'.sub 0) (hρ'.sub 0) u v hv (by omega)) r c hc (by omega)
  dsimp [leftMulBiuppBDFL]
  rw [show min b n - a = (min b n - a - 1) + 1 by omega]
  exact aux (min b n - a - 1) ρ hρ i j hj hi

private def foldBilowAuxFL {n m : ℕ} (c : ℕ) (xBar x : ℕ → ℝ) :
    ℕ → BDRep n m ℝ → RoundEnv → BDRep n m ℝ
  | 0, B, _ => B
  | d + 1, B, ρ =>
    leftMulElemLowBDFL (c - (d + 1)) (xBar (c - (d + 1))) (x (c - (d + 1)))
      (foldBilowAuxFL c xBar x d B (ρ.sub 0)) (ρ.sub 1)

/-- Floating-point left-multiplication of `B : BDRep n m ℝ` by `bilow n a b xBar x`. -/
def leftMulBilowBDFL {n m : ℕ} (a b : ℕ) (xBar x : ℕ → ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  foldBilowAuxFL (min b n) xBar x (min b n - a) B ρ

theorem leftMulBilowBDFL_isUnitNormalized {n m : ℕ} (a b : ℕ) (xBar x : ℕ → ℝ)
    {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (leftMulBilowBDFL a b xBar x B ρ).IsUnitNormalized := by
  dsimp [leftMulBilowBDFL]; generalize min b n - a = d
  induction d generalizing ρ with
  | zero => exact hB
  | succ _ ih => exact leftMulElemLowBDFL_isUnitNormalized _ _ _ (ih (ρ.sub 0)) (ρ.sub 1)

private theorem foldBilowAuxFL_spec {n m : ℕ} (c : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {xBar₀ x₀ xBar x : ℕ → ℝ} {B₀ B : BDRep n m ℝ}
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized) (hpsB : BDRep.PosScaled B₀ B) :
    ∀ d ≤ c, ∀ (ρ : RoundEnv), ρ.BoundedBy μ →
      (∀ p, c - d ≤ p → p < c → 0 ≤ xBar₀ p) → (∀ p, c - d ≤ p → p < c → 0 ≤ x₀ p) →
      (∀ p, c - d ≤ p → p < c → PosScale (xBar₀ p) (xBar p)) →
      (∀ p, c - d ≤ p → p < c → PosScale (x₀ p) (x p)) →
      let res₀ := foldBilowAuxFL c xBar₀ x₀ d B₀ RoundEnv.zero
      let res := foldBilowAuxFL c xBar x d B ρ
      res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
        res₀.eval = rangeProdAsc (c - d) c (fun p ↦ elemLow n p (xBar₀ p) (x₀ p)) * B₀.eval ∧
        BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
        HasRelMinorPerturb (stepRelBound (d * (121 * (m + 1))) μ)
          (rangeProdAsc (c - d) c (fun p ↦ elemLow n p (xBar p) (x p)) * B.eval) res.eval
  | 0, _, _, _, _, _, _, _ =>
    ⟨hB₀, hB₀_u, by simp [foldBilowAuxFL], hpsB, hpsB.isNonneg hB₀, by
      dsimp only [foldBilowAuxFL]
      rw [Nat.zero_mul, Nat.sub_zero, rangeProdAsc_of_le le_rfl, Matrix.one_mul]
      exact refl_step μ B.eval⟩
  | d + 1, hdc, ρ, hρ, hxB0, hx0, hpsxB, hpsx => by
    obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, hm_pert⟩ :=
      foldBilowAuxFL_spec c hμ0 hμ1 hB₀ hB₀_u hpsB d (by omega) (ρ.sub 0) (hρ.sub 0)
        (fun p h1 h2 ↦ hxB0 p (by omega) h2) (fun p h1 h2 ↦ hx0 p (by omega) h2)
        (fun p h1 h2 ↦ hpsxB p (by omega) h2) (fun p h1 h2 ↦ hpsx p (by omega) h2)
    dsimp only [foldBilowAuxFL]; simp only [RoundEnv.sub_zero]
    set p := c - (d + 1)
    obtain ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, hr_nn, hr_pert⟩ := leftMulElemLowBDFL_spec p hμ0 hμ1
      (hρ.sub 1) (hxB0 p le_rfl (by omega)) (hx0 p le_rfl (by omega)) hm0_nn hm0_u
      (hpsxB p le_rfl (by omega)) (hpsx p le_rfl (by omega)) hm_ps
    refine ⟨hr0_nn, hr0_u, ?_, hr_ps, hr_nn, ?_⟩
    · rw [hr0_ev, hm0_ev, rangeProdAsc_succ_left (by omega : p < c),
        show p + 1 = c - d by omega, Matrix.mul_assoc]
    · have hB_nn : B.IsNonneg := hpsB.isNonneg hB₀
      have hcn_el : (elemLow n p (xBar p) (x p)).IsTotallyNonnegRect :=
        isTotallyNonnegRect_elemLow n p
          ((hpsxB p le_rfl (by omega)).nonneg (hxB0 p le_rfl (by omega)))
          ((hpsx p le_rfl (by omega)).nonneg (hx0 p le_rfl (by omega)))
      have hcn_rp :
          (rangeProdAsc (c - d) c (fun q ↦ elemLow n q (xBar q) (x q)) *
            B.eval).IsTotallyNonnegRect :=
        (isTotallyNonnegRect_rangeProdAsc fun q hq1 hq2 ↦ isTotallyNonnegRect_elemLow n q
          ((hpsxB q (by omega) hq2).nonneg (hxB0 q (by omega) hq2))
          ((hpsx q (by omega) hq2).nonneg (hx0 q (by omega) hq2))).mul
          (B.isTotallyNonnegRect hB_nn)
      have hstep := (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcn_el hcn_rp
        (refl_step μ (elemLow n p (xBar p) (x p))) hm_pert).trans_stepRelBound hμ0 hμ1 hr_pert
      rw [rangeProdAsc_succ_left (by omega : p < c), show p + 1 = c - d by omega, Matrix.mul_assoc]
      exact hstep.mono (stepRelBound_mono_left (le_of_eq (by ring)) hμ0 hμ1)

/-- Full floating-point specification of `leftMulBilowBDFL`. -/
theorem leftMulBilowBDFL_spec {n m : ℕ} (a b : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {xBar₀ x₀ xBar x : ℕ → ℝ} {B₀ B : BDRep n m ℝ}
    (hxB₀ : ∀ p, a ≤ p → p < b → 0 ≤ xBar₀ p) (hx₀ : ∀ p, a ≤ p → p < b → 0 ≤ x₀ p)
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsxB : ∀ p, a ≤ p → p < b → PosScale (xBar₀ p) (xBar p))
    (hpsx : ∀ p, a ≤ p → p < b → PosScale (x₀ p) (x p)) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := leftMulBilowBDFL a b xBar₀ x₀ B₀ RoundEnv.zero
    let res := leftMulBilowBDFL a b xBar x B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = bilow n a b xBar₀ x₀ * B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound ((min b n - a) * (121 * (m + 1))) μ)
        (bilow n a b xBar x * B.eval) res.eval := by
  have h := foldBilowAuxFL_spec (min b n) hμ0 hμ1 hB₀ hB₀_u hpsB (min b n - a)
    (Nat.sub_le _ _) ρ hρ (fun p _ _ ↦ hxB₀ p (by omega) (by omega))
    (fun p _ _ ↦ hx₀ p (by omega) (by omega))
    (fun p _ _ ↦ hpsxB p (by omega) (by omega)) (fun p _ _ ↦ hpsx p (by omega) (by omega))
  dsimp only [leftMulBilowBDFL]
  rcases le_or_gt (min b n) a with hle | _
  · have hsub : min b n - a = 0 := Nat.sub_eq_zero_of_le hle
    rw [hsub] at h ⊢
    rw [← bilow_min_dim, bilow_eq_rangeProdAsc, ← bilow_min_dim, bilow_eq_rangeProdAsc]
    simpa [rangeProdAsc_of_le hle] using h
  · have hsub : min b n - (min b n - a) = a := by omega
    rw [hsub] at h
    rw [← bilow_min_dim, bilow_eq_rangeProdAsc, ← bilow_min_dim, bilow_eq_rangeProdAsc]
    exact h

theorem leftMulBilowBDFL_row_eq_of_lt {n m : ℕ} (a b : ℕ) (xBar x : ℕ → ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) {i : Fin n} (hi : (i : ℕ) < a) (j : Fin m) :
    (leftMulBilowBDFL a b xBar x B ρ).gBar i j = B.gBar i j ∧
      (leftMulBilowBDFL a b xBar x B ρ).g i j = B.g i j := by
  dsimp [leftMulBilowBDFL]
  by_cases hab : a ≤ min b n
  · have aux : ∀ d, d ≤ min b n - a → ∀ (ρ' : RoundEnv),
        (foldBilowAuxFL (min b n) xBar x d B ρ').gBar i j = B.gBar i j ∧
          (foldBilowAuxFL (min b n) xBar x d B ρ').g i j = B.g i j := fun d ↦ by
      induction d with
      | zero => intro _ _; exact ⟨rfl, rfl⟩
      | succ d ih =>
        intro hd ρ'
        dsimp only [foldBilowAuxFL]
        obtain ⟨h1, h2⟩ := leftMulElemLowBDFL_row_eq_of_lt (min b n - (d + 1)) _ _
          (foldBilowAuxFL (min b n) xBar x d B (ρ'.sub 0)) (ρ'.sub 1) (i := i) (by omega) j
        obtain ⟨h3, h4⟩ := ih (by omega) (ρ'.sub 0)
        exact ⟨h1.trans h3, h2.trans h4⟩
    exact aux (min b n - a) le_rfl ρ
  · rw [Nat.sub_eq_zero_of_le (by omega)]; exact ⟨rfl, rfl⟩

end LeftRangeFL

/-! ### 2. Transpose-dual floating-point right updates -/

section RightUpdatesFL

/-- Local $O(n)$ floating-point right-multiplication of `B : BDRep n m ℝ` by `elemLow m p u v`. -/
def rightMulElemLowBDFL {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  (leftMulElemUppBDFL p u v B.transpose ρ).transpose

theorem rightMulElemLowBDFL_isUnitNormalized {n m : ℕ} (p : ℕ) (u v : ℝ) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (rightMulElemLowBDFL p u v B ρ).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (leftMulElemUppBDFL_isUnitNormalized p u v (BDRep.isUnitNormalized_transpose_iff.mpr hB) ρ)

theorem rightMulElemLowBDFL_spec {n m : ℕ} (p : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u v : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsu : PosScale u₀ u) (hpsv : PosScale v₀ v) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := rightMulElemLowBDFL p u₀ v₀ B₀ RoundEnv.zero
    let res := rightMulElemLowBDFL p u v B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = B₀.eval * elemLow m p u₀ v₀ ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (60 * (n + 1)) μ)
        (B.eval * elemLow m p u v) res.eval := by
  obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ :=
    leftMulElemUppBDFL_spec p hμ0 hμ1 hρ hu₀ hv₀ (BDRep.isNonneg_transpose_iff.mpr hB₀)
      (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u) hpsu hpsv hpsB.transpose
  refine ⟨BDRep.isNonneg_transpose_iff.mpr h0_nn,
    BDRep.isUnitNormalized_transpose_iff.mpr h0_u, ?_, h_ps.transpose,
    BDRep.isNonneg_transpose_iff.mpr h_nn, ?_⟩
  · rw [rightMulElemLowBDFL, BDRep.transpose_eval, h0_ev, BDRep.transpose_eval,
      Matrix.transpose_mul, Matrix.transpose_transpose, transpose_elemUpp]
  · rw [← hasRelMinorPerturb_transpose_iff, rightMulElemLowBDFL, BDRep.transpose_eval,
      Matrix.transpose_mul, transpose_elemLow, ← BDRep.transpose_eval]
    exact h_pert

theorem rightMulElemLowBDFL_mul_pert {n m : ℕ} (p : ℕ) {ku kv kB : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u v : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsu : PosScale u₀ u) (hpsv : PosScale v₀ v) (hpsB : BDRep.PosScaled B₀ B)
    (hru : RelApprox ku μ u₀ u) (hrv : RelApprox kv μ v₀ v)
    (hrB : HasRelMinorPerturb (stepRelBound kB μ) B₀.eval B.eval) :
    HasRelMinorPerturb (stepRelBound (ku + kv + kB + 60 * (n + 1)) μ)
      (B₀.eval * elemLow m p u₀ v₀) (rightMulElemLowBDFL p u v B ρ).eval := by
  have hBtr : HasRelMinorPerturb (stepRelBound kB μ) B₀.transpose.eval B.transpose.eval := by
    rw [BDRep.transpose_eval, BDRep.transpose_eval]; exact hrB.transpose
  have h := leftMulElemUppBDFL_mul_pert p hμ0 hμ1 hρ hu₀ hv₀ (BDRep.isNonneg_transpose_iff.mpr hB₀)
    (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u) hpsu hpsv hpsB.transpose hru hrv hBtr
  rw [← hasRelMinorPerturb_transpose_iff, rightMulElemLowBDFL, BDRep.transpose_eval,
    Matrix.transpose_mul, transpose_elemLow, ← BDRep.transpose_eval B₀]
  exact h

theorem rightMulElemLowBDFL_col_eq_of_lt {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) (i : Fin n) {j : Fin m} (hj : (j : ℕ) < p) :
    (rightMulElemLowBDFL p u v B ρ).gBar i j = B.gBar i j ∧
      (rightMulElemLowBDFL p u v B ρ).g i j = B.g i j :=
  leftMulElemUppBDFL_row_eq_of_lt p u v B.transpose ρ hj i

theorem rightMulElemLowBDFL_firstRow_subdiag {n m : ℕ} (p : ℕ) (u v : ℝ) {B : BDRep n m ℝ}
    (ρ : RoundEnv)
    (hrow : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = 0 → 1 ≤ (j : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin n) (j : Fin m) (hi : (i : ℕ) = 0) (hj : 1 ≤ (j : ℕ)) :
    (rightMulElemLowBDFL p u v B ρ).gBar i j = 1 ∧
      (rightMulElemLowBDFL p u v B ρ).g i j = 0 :=
  leftMulElemUppBDFL_firstCol_subdiag p u v ρ (fun a b ha hb ↦ hrow b a ha hb) j i hi hj

theorem rightMulElemLowBDFL_firstRow_gBar_eq_of_le {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) {i : Fin n} (hi : (i : ℕ) = 0) {j : Fin m} (hj : (j : ℕ) ≤ p) :
    (rightMulElemLowBDFL p u v B ρ).gBar i j = B.gBar i j :=
  leftMulElemUppBDFL_firstCol_gBar_eq_of_le p u v B.transpose ρ hj hi

theorem rightMulElemLowBDFL_zero_one_firstRow_tail {n m : ℕ} (p : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {B : BDRep n m ℝ}
    (htail : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = 0 → p + 2 ≤ (j : ℕ) → B.gBar i j = 1)
    (i : Fin n) (j : Fin m) (hi : (i : ℕ) = 0) (hj : p + 1 ≤ (j : ℕ)) :
    (rightMulElemLowBDFL p 0 1 B ρ).gBar i j = 1 :=
  leftMulElemUppBDFL_zero_one_firstCol_tail p hμ1 hρ (fun a b ha hb ↦ htail b a ha hb) j i hi hj

/-- Local $O(n)$ floating-point right-multiplication of `B : BDRep n m ℝ` by `elemUpp m p u v`. -/
def rightMulElemUppBDFL {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  (leftMulElemLowBDFL p u v B.transpose ρ).transpose

theorem rightMulElemUppBDFL_isUnitNormalized {n m : ℕ} (p : ℕ) (u v : ℝ) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (rightMulElemUppBDFL p u v B ρ).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (leftMulElemLowBDFL_isUnitNormalized p u v (BDRep.isUnitNormalized_transpose_iff.mpr hB) ρ)

theorem rightMulElemUppBDFL_spec {n m : ℕ} (p : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u v : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsu : PosScale u₀ u) (hpsv : PosScale v₀ v) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := rightMulElemUppBDFL p u₀ v₀ B₀ RoundEnv.zero
    let res := rightMulElemUppBDFL p u v B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = B₀.eval * elemUpp m p u₀ v₀ ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (121 * (n + 1)) μ)
        (B.eval * elemUpp m p u v) res.eval := by
  obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ :=
    leftMulElemLowBDFL_spec p hμ0 hμ1 hρ hu₀ hv₀ (BDRep.isNonneg_transpose_iff.mpr hB₀)
      (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u) hpsu hpsv hpsB.transpose
  refine ⟨BDRep.isNonneg_transpose_iff.mpr h0_nn,
    BDRep.isUnitNormalized_transpose_iff.mpr h0_u, ?_, h_ps.transpose,
    BDRep.isNonneg_transpose_iff.mpr h_nn, ?_⟩
  · rw [rightMulElemUppBDFL, BDRep.transpose_eval, h0_ev, BDRep.transpose_eval,
      Matrix.transpose_mul, Matrix.transpose_transpose, transpose_elemLow]
  · rw [← hasRelMinorPerturb_transpose_iff, rightMulElemUppBDFL, BDRep.transpose_eval,
      Matrix.transpose_mul, transpose_elemUpp, ← BDRep.transpose_eval]
    exact h_pert

theorem rightMulElemUppBDFL_mul_pert {n m : ℕ} (p : ℕ) {ku kv kB : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u v : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsu : PosScale u₀ u) (hpsv : PosScale v₀ v) (hpsB : BDRep.PosScaled B₀ B)
    (hru : RelApprox ku μ u₀ u) (hrv : RelApprox kv μ v₀ v)
    (hrB : HasRelMinorPerturb (stepRelBound kB μ) B₀.eval B.eval) :
    HasRelMinorPerturb (stepRelBound (ku + kv + kB + 121 * (n + 1)) μ)
      (B₀.eval * elemUpp m p u₀ v₀) (rightMulElemUppBDFL p u v B ρ).eval := by
  have hBtr : HasRelMinorPerturb (stepRelBound kB μ) B₀.transpose.eval B.transpose.eval := by
    rw [BDRep.transpose_eval, BDRep.transpose_eval]; exact hrB.transpose
  have h := leftMulElemLowBDFL_mul_pert p hμ0 hμ1 hρ hu₀ hv₀ (BDRep.isNonneg_transpose_iff.mpr hB₀)
    (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u) hpsu hpsv hpsB.transpose hru hrv hBtr
  rw [← hasRelMinorPerturb_transpose_iff, rightMulElemUppBDFL, BDRep.transpose_eval,
    Matrix.transpose_mul, transpose_elemUpp, ← BDRep.transpose_eval B₀]
  exact h

theorem rightMulElemUppBDFL_col_eq_of_lt {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) (i : Fin n) {j : Fin m} (hj : (j : ℕ) < p) :
    (rightMulElemUppBDFL p u v B ρ).gBar i j = B.gBar i j ∧
      (rightMulElemUppBDFL p u v B ρ).g i j = B.g i j :=
  leftMulElemLowBDFL_row_eq_of_lt p u v B.transpose ρ hj i

/-- Floating-point right-multiplication of `B : BDRep n m ℝ` by `bilow m a b xBar x`. -/
def rightMulBilowBDFL {n m : ℕ} (a b : ℕ) (xBar x : ℕ → ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  (leftMulBiuppBDFL a b xBar x B.transpose ρ).transpose

theorem rightMulBilowBDFL_isUnitNormalized {n m : ℕ} (a b : ℕ) (xBar x : ℕ → ℝ)
    {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (rightMulBilowBDFL a b xBar x B ρ).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (leftMulBiuppBDFL_isUnitNormalized a b xBar x (BDRep.isUnitNormalized_transpose_iff.mpr hB) ρ)

theorem rightMulBilowBDFL_spec {n m : ℕ} (a b : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {xBar₀ x₀ xBar x : ℕ → ℝ} {B₀ B : BDRep n m ℝ}
    (hxB₀ : ∀ p, a ≤ p → p < b → 0 ≤ xBar₀ p) (hx₀ : ∀ p, a ≤ p → p < b → 0 ≤ x₀ p)
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsxB : ∀ p, a ≤ p → p < b → PosScale (xBar₀ p) (xBar p))
    (hpsx : ∀ p, a ≤ p → p < b → PosScale (x₀ p) (x p)) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := rightMulBilowBDFL a b xBar₀ x₀ B₀ RoundEnv.zero
    let res := rightMulBilowBDFL a b xBar x B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = B₀.eval * bilow m a b xBar₀ x₀ ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound ((min b m - a) * (60 * (n + 1))) μ)
        (B.eval * bilow m a b xBar x) res.eval := by
  obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ :=
    leftMulBiuppBDFL_spec a b hμ0 hμ1 hρ hxB₀ hx₀ (BDRep.isNonneg_transpose_iff.mpr hB₀)
      (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u) hpsxB hpsx hpsB.transpose
  refine ⟨BDRep.isNonneg_transpose_iff.mpr h0_nn,
    BDRep.isUnitNormalized_transpose_iff.mpr h0_u, ?_, h_ps.transpose,
    BDRep.isNonneg_transpose_iff.mpr h_nn, ?_⟩
  · rw [rightMulBilowBDFL, BDRep.transpose_eval, h0_ev, BDRep.transpose_eval,
      Matrix.transpose_mul, Matrix.transpose_transpose, transpose_biupp]
  · rw [← hasRelMinorPerturb_transpose_iff, rightMulBilowBDFL, BDRep.transpose_eval,
      Matrix.transpose_mul, transpose_bilow, ← BDRep.transpose_eval]
    exact h_pert

theorem rightMulBilowBDFL_col_eq_of_lt {n m : ℕ} (a b : ℕ) (xBar x : ℕ → ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) (i : Fin n) {j : Fin m} (hj : (j : ℕ) < a) :
    (rightMulBilowBDFL a b xBar x B ρ).gBar i j = B.gBar i j ∧
      (rightMulBilowBDFL a b xBar x B ρ).g i j = B.g i j :=
  leftMulBiuppBDFL_row_eq_of_lt a b xBar x B.transpose ρ hj i

/-- Floating-point right-multiplication of `B : BDRep n m ℝ` by `biupp m a b yBar y`. -/
def rightMulBiuppBDFL {n m : ℕ} (a b : ℕ) (yBar y : ℕ → ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  (leftMulBilowBDFL a b yBar y B.transpose ρ).transpose

theorem rightMulBiuppBDFL_isUnitNormalized {n m : ℕ} (a b : ℕ) (yBar y : ℕ → ℝ)
    {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (rightMulBiuppBDFL a b yBar y B ρ).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (leftMulBilowBDFL_isUnitNormalized a b yBar y (BDRep.isUnitNormalized_transpose_iff.mpr hB) ρ)

theorem rightMulBiuppBDFL_spec {n m : ℕ} (a b : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {yBar₀ y₀ yBar y : ℕ → ℝ} {B₀ B : BDRep n m ℝ}
    (hyB₀ : ∀ p, a ≤ p → p < b → 0 ≤ yBar₀ p) (hy₀ : ∀ p, a ≤ p → p < b → 0 ≤ y₀ p)
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsyB : ∀ p, a ≤ p → p < b → PosScale (yBar₀ p) (yBar p))
    (hpsy : ∀ p, a ≤ p → p < b → PosScale (y₀ p) (y p)) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := rightMulBiuppBDFL a b yBar₀ y₀ B₀ RoundEnv.zero
    let res := rightMulBiuppBDFL a b yBar y B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = B₀.eval * biupp m a b yBar₀ y₀ ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound ((min b m - a) * (121 * (n + 1))) μ)
        (B.eval * biupp m a b yBar y) res.eval := by
  obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ :=
    leftMulBilowBDFL_spec a b hμ0 hμ1 hρ hyB₀ hy₀ (BDRep.isNonneg_transpose_iff.mpr hB₀)
      (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u) hpsyB hpsy hpsB.transpose
  refine ⟨BDRep.isNonneg_transpose_iff.mpr h0_nn,
    BDRep.isUnitNormalized_transpose_iff.mpr h0_u, ?_, h_ps.transpose,
    BDRep.isNonneg_transpose_iff.mpr h_nn, ?_⟩
  · rw [rightMulBiuppBDFL, BDRep.transpose_eval, h0_ev, BDRep.transpose_eval,
      Matrix.transpose_mul, Matrix.transpose_transpose, transpose_bilow]
  · rw [← hasRelMinorPerturb_transpose_iff, rightMulBiuppBDFL, BDRep.transpose_eval,
      Matrix.transpose_mul, transpose_biupp, ← BDRep.transpose_eval]
    exact h_pert

end RightUpdatesFL

end
end Papers.arxiv_2510_10502
