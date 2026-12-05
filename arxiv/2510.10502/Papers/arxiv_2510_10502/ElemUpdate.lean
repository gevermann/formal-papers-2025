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

public import Papers.arxiv_2510_10502.ElemUppUpdate

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Elementary Lower and Range-Indexed Bidiagonal Updates on Condensed Representations

This module formalizes local $O(m)$ subtraction-free left elementary lower updates and
range-indexed left and right bidiagonal updates on rectangular condensed representations
$\mathcal{BD}(A) = (\{\bar{g}_{ij}, g_{ij}\})$ for Rong Huang and Jungong Xue
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.leftMulUnitElemLowBD`, `Papers.arxiv_2510_10502.leftMulElemLowBD`:
  local $O(m)$ subtraction-free left updates on `BDRep n m R` by `elemLow` with `.eval`,
  `.IsNonneg`, and `.IsUnitNormalized` preservation.
* `Papers.arxiv_2510_10502.leftMulBiuppBD`, `Papers.arxiv_2510_10502.leftMulBilowBD`,
  `Papers.arxiv_2510_10502.rightMulElemLowBD`, `Papers.arxiv_2510_10502.rightMulElemUppBD`,
  `Papers.arxiv_2510_10502.rightMulBilowBD`, `Papers.arxiv_2510_10502.rightMulBiuppBD`:
  range-indexed and transpose-dual bidiagonal updates on `BDRep n m R`.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{pt1}`, lines 420–456, 493–497).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

section LeftMulElemLow

private theorem lowerFactor_congr_band {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B₁ B₂ : BDRep n m R} {k : ℕ} (hk : 1 ≤ k)
    (hbar : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) + k → B₁.gBar i j = B₂.gBar i j)
    (hg : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) + k → B₁.g i j = B₂.g i j) :
    B₁.lowerFactor k = B₂.lowerFactor k := by
  rw [BDRep.lowerFactor_eq_bilow_zero _ hk, BDRep.lowerFactor_eq_bilow_zero _ hk]
  refine bilow_congr_active (fun q hq ↦ ?_) (fun q _ ↦ ?_)
  · rw [ite_eq_left ⟨Nat.zero_le _, hq⟩, ite_eq_left ⟨Nat.zero_le _, hq⟩]
    split_ifs with hp <;> [exact hbar _ _ (by dsimp; omega); rfl]
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    split_ifs with hp <;> [exact hg _ _ (by dsimp; omega); rfl]
private theorem diagFactor_congr_band {n m : ℕ} {R : Type*} [Zero R] {B₁ B₂ : BDRep n m R}
    (hg : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) → B₁.g i j = B₂.g i j) :
    B₁.diagFactor = B₂.diagFactor := by
  ext i j; rw [BDRep.diagFactor_def, BDRep.diagFactor_def,
    Matrix.rectDiagMatrix_apply, Matrix.rectDiagMatrix_apply]
  split_ifs with hij <;> [exact hg _ _ rfl; rfl]
private theorem upperFactor_congr_band {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B₁ B₂ : BDRep n m R} {l : ℕ} (hl : 1 ≤ l)
    (hbar : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = (i : ℕ) + l → B₁.gBar i j = B₂.gBar i j)
    (hg : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = (i : ℕ) + l → B₁.g i j = B₂.g i j) :
    B₁.upperFactor l = B₂.upperFactor l := by
  rw [BDRep.upperFactor_eq_biupp_zero _ hl, BDRep.upperFactor_eq_biupp_zero _ hl]
  refine biupp_congr_active (fun q hq ↦ ?_) (fun q _ ↦ ?_)
  · rw [ite_eq_left ⟨Nat.zero_le _, hq⟩, ite_eq_left ⟨Nat.zero_le _, hq⟩]
    split_ifs with hp <;> [exact hbar _ _ (by dsimp; omega); rfl]
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    split_ifs with hp <;> [exact hg _ _ (by dsimp; omega); rfl]
private def lowerSlotBar {n m : ℕ} {R : Type*} [One R] (B : BDRep n m R) (k q : ℕ) : R :=
  if hq : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1 then B.gBar ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ else 1
private def lowerSlotOff {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) (k q : ℕ) : R :=
  if hq : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1 then B.g ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ else 0
private theorem leftMulElemUppBD_nonneg_and_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulElemUppBD p u v B).IsNonneg ∧
      (leftMulElemUppBD p u v B).eval = elemUpp n p u v * B.eval :=
  ⟨leftMulElemUppBD_isNonneg p hu hv hB, leftMulElemUppBD_eval p hu hv hB⟩

/-- Zero-row tail property of partial lower-factor products: for any `B : BDRep n m R` and
`k : ℕ`, row `i` of `(L_k ⋯ L_1) D (U_1 ⋯ U_{m-1})` vanishes whenever `m + k ≤ (i : ℕ)`. -/
theorem BDRep.lowerProd_diag_upperProd_eq_zero_of_ge {n m : ℕ} {R : Type*} [Semiring R]
    (B : BDRep n m R) (k : ℕ) {i : Fin n} (hi : m + k ≤ (i : ℕ)) (j : Fin m) :
    (rangeProdDesc 1 (k + 1) B.lowerFactor * B.diagFactor *
      rangeProdAsc 1 m B.upperFactor) i j = 0 := by
  have hLD : ∀ d (r : Fin n) (s : Fin m), m + d ≤ (r : ℕ) →
      (rangeProdDesc 1 (d + 1) B.lowerFactor * B.diagFactor) r s = 0 := by
    intro d; induction d with
    | zero =>
      intro r s hr
      rw [rangeProdDesc_of_le le_rfl, Matrix.one_mul, BDRep.diagFactor_def,
        Matrix.rectDiagMatrix_apply, dite_eq_right (by have := s.2; omega)]
    | succ d ih =>
      intro r s hr
      rw [rangeProdDesc_succ_right (by omega : 1 ≤ d + 1), Matrix.mul_assoc,
        B.lowerFactor_def, bilow_mul_apply, ih r s (by omega), mul_zero, zero_add]
      by_cases h0 : 0 < (r : ℕ)
      · rw [dite_eq_left h0, ih ⟨(r : ℕ) - 1, by omega⟩ s (by dsimp; omega), mul_zero]
      · exact dite_eq_right h0
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun s _ ↦ by rw [hLD k i s hi, zero_mul]
/-- Local $O(m)$ subtraction-free left-multiplication of `B : BDRep n m R` by a unit-diagonal
elementary lower bidiagonal matrix `elemLow n p u₀ w` (`u₀ ∈ {0, 1}`). -/
def leftMulUnitElemLowBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u₀ w : R) (B : BDRep n m R) : BDRep n m R :=
  if n ≤ p + 1 then leftMulElemUppBD p u₀ 0 B
  else
    let out := passThroughLL n p
      (fun q ↦ if q = p then u₀ else lowerSlotBar B (p + 2) q)
      (fun q ↦ if q = p then w else lowerSlotOff B (p + 2) q)
      (lowerSlotBar B (p + 1)) (lowerSlotOff B (p + 1))
    { gBar := of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = (j : ℕ) + (p + 1) then out.xBar ((j : ℕ) + p)
        else if (i : ℕ) = (j : ℕ) + (p + 2) then out.yBar ((j : ℕ) + (p + 1)) else B.gBar i j
      g := of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = (j : ℕ) + (p + 1) then out.x ((j : ℕ) + p)
        else if (i : ℕ) = (j : ℕ) + (p + 2) then out.y ((j : ℕ) + (p + 1)) else B.g i j }
/-- Unit-normalization preservation of `leftMulUnitElemLowBD` when `u₀ ∈ {0, 1}`. -/
theorem leftMulUnitElemLowBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) {u₀ : R} (hu₀ : u₀ = 0 ∨ u₀ = 1) (w : R) {B : BDRep n m R}
    (hB : B.IsUnitNormalized) : (leftMulUnitElemLowBD p u₀ w B).IsUnitNormalized := by
  dsimp [leftMulUnitElemLowBD]; by_cases hnp : n ≤ p + 1
  · rw [ite_eq_left hnp]; exact leftMulElemUppBD_isUnitNormalized p u₀ 0 hB
  · rw [ite_eq_right hnp]
    have hslot : ∀ k, 1 ≤ k → ∀ q, lowerSlotBar B k q = 0 ∨ lowerSlotBar B k q = 1 :=
      fun k _ q ↦ by
        dsimp [lowerSlotBar]; split_ifs; exacts [hB _ _ (by dsimp; omega), Or.inr rfl]
    obtain ⟨hx_u, hy_u⟩ := passThroughLL_unit_of_unit n p
      (xBar := fun q ↦ if q = p then u₀ else lowerSlotBar B (p + 2) q)
      (x := fun q ↦ if q = p then w else lowerSlotOff B (p + 2) q)
      (yBar := lowerSlotBar B (p + 1)) (y := lowerSlotOff B (p + 1))
      (fun q ↦ by split_ifs; exacts [hu₀, hslot (p + 2) (by omega) q]) (hslot (p + 1) (by omega))
    intro i j hij; dsimp only [Matrix.of_apply]; split_ifs; exacts [hx_u _, hy_u _, hB i j hij]
private theorem leftMulUnitElemLowBD_nonneg_and_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u₀ w : R} (hu₀ : 0 ≤ u₀) (hw : 0 ≤ w) {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulUnitElemLowBD p u₀ w B).IsNonneg ∧
      (leftMulUnitElemLowBD p u₀ w B).eval = elemLow n p u₀ w * B.eval := by
  dsimp [leftMulUnitElemLowBD]; by_cases hnp : n ≤ p + 1
  · rw [ite_eq_left hnp, elemLow_eq_elemUpp_of_le hnp]
    exact leftMulElemUppBD_nonneg_and_eval p hu₀ le_rfl hB
  · rw [ite_eq_right hnp]; have hp1 : p + 1 < n := by omega
    let mBar : ℕ → R := fun q ↦ if q = p then u₀ else lowerSlotBar B (p + 2) q
    let mOff : ℕ → R := fun q ↦ if q = p then w else lowerSlotOff B (p + 2) q
    set out := passThroughLL n p mBar mOff (lowerSlotBar B (p + 1)) (lowerSlotOff B (p + 1))
    let B' : BDRep n m R :=
      { gBar := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + (p + 1) then out.xBar ((j : ℕ) + p)
          else if (i : ℕ) = (j : ℕ) + (p + 2) then out.yBar ((j : ℕ) + (p + 1)) else B.gBar i j
        g := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + (p + 1) then out.x ((j : ℕ) + p)
          else if (i : ℕ) = (j : ℕ) + (p + 2) then out.y ((j : ℕ) + (p + 1)) else B.g i j }
    change B'.IsNonneg ∧ B'.eval = elemLow n p u₀ w * B.eval
    have hxb_nn : ∀ k, 1 ≤ k → ∀ q, 0 ≤ lowerSlotBar B k q := fun k _ q ↦ by
      dsimp [lowerSlotBar]; split_ifs; exacts [hB.1 _ _ (by dsimp; omega), zero_le_one]
    have hx_nn : ∀ k q, 0 ≤ lowerSlotOff B k q := fun k q ↦ by
      dsimp [lowerSlotOff]; split_ifs; exacts [hB.2 _ _, le_rfl]
    have hmBar_nn : ∀ q, p ≤ q → q < n → 0 ≤ mBar q := fun q _ _ ↦ by
      dsimp [mBar]; split_ifs; exacts [hu₀, hxb_nn (p + 2) (by omega) q]
    have hmOff_nn : ∀ q, p ≤ q → q + 1 < n → 0 ≤ mOff q := fun q _ _ ↦ by
      dsimp [mOff]; split_ifs; exacts [hw, hx_nn (p + 2) q]
    have hL1Bar_nn : ∀ q, p ≤ q → q < n → 0 ≤ lowerSlotBar B (p + 1) q :=
      fun q _ _ ↦ hxb_nn (p + 1) (by omega) q
    have hL1Off_nn : ∀ q, p ≤ q → q + 1 < n → 0 ≤ lowerSlotOff B (p + 1) q :=
      fun q _ _ ↦ hx_nn (p + 1) q
    obtain ⟨hxBar_o, hx_o, hyBar_o, hy_o, _⟩ :=
      passThroughLL_nonneg_and_unit n p hmBar_nn hmOff_nn hL1Bar_nn hL1Off_nn
    have hgB' : ∀ i j, B'.gBar i j = if (i : ℕ) = (j : ℕ) + (p + 1) then out.xBar ((j : ℕ) + p)
        else if (i : ℕ) = (j : ℕ) + (p + 2) then out.yBar ((j : ℕ) + (p + 1)) else B.gBar i j :=
      fun _ _ ↦ rfl
    have hg' : ∀ i j, B'.g i j = if (i : ℕ) = (j : ℕ) + (p + 1) then out.x ((j : ℕ) + p)
        else if (i : ℕ) = (j : ℕ) + (p + 2) then out.y ((j : ℕ) + (p + 1)) else B.g i j :=
      fun _ _ ↦ rfl
    refine ⟨⟨fun i j hij ↦ by rw [hgB']; split_ifs; exacts [hxBar_o _, hyBar_o _, hB.1 i j hij],
      fun i j ↦ by rw [hg']; split_ifs; exacts [hx_o _, hy_o _, hB.2 i j]⟩, ?_⟩
    let b₁ := min (n - 1) (m + p); let b₂ := min (n - 1) (m + p + 1)
    have hb_le : p ≤ b₁ ∧ p + 1 ≤ b₂ ∧ b₂ ≤ n := ⟨by omega, by omega, by omega⟩
    have hcomm_hi : ∀ d, min n (p + 3) + d ≤ n →
        elemLow n p u₀ w * rangeProdDesc (min n (p + 3)) (min n (p + 3) + d) B.lowerFactor =
          rangeProdDesc (min n (p + 3)) (min n (p + 3) + d) B'.lowerFactor * elemLow n p u₀ w := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hdn; let c := min n (p + 3) + d
        have hc_eq : B'.lowerFactor c = B.lowerFactor c := lowerFactor_congr_band (by omega)
          (fun i j _ ↦ by
            rw [hgB', ite_eq_right (by dsimp [c] at *; omega),
              ite_eq_right (by dsimp [c] at *; omega)])
          (fun i j _ ↦ by
            rw [hg', ite_eq_right (by dsimp [c] at *; omega),
              ite_eq_right (by dsimp [c] at *; omega)])
        rw [show min n (p + 3) + (d + 1) = c + 1 from rfl,
          rangeProdDesc_succ_right (Nat.le_add_right _ d),
          rangeProdDesc_succ_right (Nat.le_add_right _ d), ← Matrix.mul_assoc,
          B.lowerFactor_def, elemLow_mul_bilow_comm hp1 (by dsimp [c] at *; omega),
          ← B.lowerFactor_def, ← hc_eq, Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc]
    have hmerge : elemLow n p u₀ w * rangeProdDesc (p + 2) (min n (p + 3)) B.lowerFactor =
        bilow n p b₂ mBar mOff := by
      have helem : elemLow n p u₀ w = bilow n p (p + 1) mBar mOff := by
        rw [elemLow_def]; refine bilow_congr_active (fun q _ ↦ ?_) (fun q _ ↦ ?_)
        · by_cases hq : p ≤ q ∧ q < p + 1
          · rw [ite_eq_left hq, ite_eq_left hq]; dsimp [mBar]; rw [ite_eq_left (by omega)]
          · rw [ite_eq_right hq, ite_eq_right hq]
        · by_cases hq : p ≤ q ∧ q < p + 1
          · rw [ite_eq_left hq, ite_eq_left hq]; dsimp [mOff]; rw [ite_eq_left (by omega)]
          · rw [ite_eq_right hq, ite_eq_right hq]
      by_cases hp2 : p + 2 < n
      · have hL2 : B.lowerFactor (p + 2) = bilow n (p + 1) b₂ mBar mOff := by
          rw [B.lowerFactor_def, show p + 2 - 1 = p + 1 by omega,
            show min (n - 1) (m + (p + 2) - 1) = b₂ by omega]
          refine bilow_congr_active (fun q _ ↦ ?_) (fun q _ ↦ ?_)
          · by_cases hq : p + 1 ≤ q ∧ q < b₂
            · rw [ite_eq_left hq, ite_eq_left hq]; dsimp [mBar]; rw [ite_eq_right (by omega)]; rfl
            · rw [ite_eq_right hq, ite_eq_right hq]
          · by_cases hq : p + 1 ≤ q ∧ q < b₂
            · rw [ite_eq_left hq, ite_eq_left hq]; dsimp [mOff]; rw [ite_eq_right (by omega)]; rfl
            · rw [ite_eq_right hq, ite_eq_right hq]
        rw [show min n (p + 3) = p + 3 by omega, rangeProdDesc_singleton, helem, hL2,
          bilow_mul_bilow n (Nat.le_succ p) hb_le.2.1]
      · rw [show min n (p + 3) = p + 2 by omega, rangeProdDesc_of_le le_rfl, Matrix.mul_one,
          helem, show b₂ = p + 1 by omega]
    have hL1_in : B.lowerFactor (p + 1) =
        bilow n p b₂ (lowerSlotBar B (p + 1)) (lowerSlotOff B (p + 1)) := by
      rw [B.lowerFactor_eq_bilow_zero (by omega)]
      exact bilow_eq_bilow_of_outside_id n p b₂ fun q _ hout ↦ by
        have hnact : ¬ (q + 1 < n ∧ q + 1 - (p + 1) < m ∧ p + 1 ≤ q + 1) := by
          dsimp [b₂] at hout; omega
        exact ⟨dite_eq_right hnact, fun _ ↦ dite_eq_right hnact⟩
    have hLL := passThroughLL_bilow_support n p b₂ (by omega) hb_le.2.2
      hmBar_nn hmOff_nn hL1Bar_nn hL1Off_nn
      (fun q hqb _ ↦ by
        have hqp : q ≠ p := by omega
        have hnact : ¬ (q + 1 < n ∧ q + 1 - (p + 2) < m ∧ p + 2 ≤ q + 1) := by
          dsimp [b₂] at hqb; omega
        exact ⟨(ite_eq_right hqp).trans (dite_eq_right hnact),
          fun _ ↦ (ite_eq_right hqp).trans (dite_eq_right hnact)⟩)
      (fun q hqb _ ↦ by
        have hnact : ¬ (q + 1 < n ∧ q + 1 - (p + 1) < m ∧ p + 1 ≤ q + 1) := by
          dsimp [b₂] at hqb; omega
        exact ⟨dite_eq_right hnact, fun _ ↦ dite_eq_right hnact⟩)
    have hB'2 : rangeProdDesc (p + 2) (min n (p + 3)) B'.lowerFactor =
        bilow n (p + 1) b₂ out.yBar out.y := by
      by_cases hp2 : p + 2 < n
      · rw [show min n (p + 3) = p + 3 by omega, rangeProdDesc_singleton, B'.lowerFactor_def,
          show p + 2 - 1 = p + 1 by omega, show min (n - 1) (m + (p + 2) - 1) = b₂ by omega]
        refine bilow_congr_active (fun q _ ↦ ?_) (fun q _ ↦ ?_)
        · by_cases hq : p + 1 ≤ q ∧ q < b₂
          · rw [ite_eq_left hq, ite_eq_left hq,
              dite_eq_left ⟨by dsimp [b₂] at hq; omega, by dsimp [b₂] at hq; omega, by omega⟩,
              hgB']; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            exact congrArg out.yBar (by omega)
          · rw [ite_eq_right hq, ite_eq_right hq]
        · by_cases hq : p + 1 ≤ q ∧ q < b₂
          · rw [ite_eq_left hq, ite_eq_left hq,
              dite_eq_left ⟨by dsimp [b₂] at hq; omega, by dsimp [b₂] at hq; omega, by omega⟩,
              hg']; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            exact congrArg out.y (by omega)
          · rw [ite_eq_right hq, ite_eq_right hq]
      · rw [show min n (p + 3) = p + 2 by omega, rangeProdDesc_of_le le_rfl,
          show b₂ = p + 1 by omega, bilow_of_le n le_rfl]
    have hB'1 : B'.lowerFactor (p + 1) = bilow n p b₁ out.xBar out.x := by
      rw [B'.lowerFactor_def, show p + 1 - 1 = p by omega,
        show min (n - 1) (m + (p + 1) - 1) = b₁ by omega]
      refine bilow_congr_active (fun q _ ↦ ?_) (fun q _ ↦ ?_)
      · by_cases hq : p ≤ q ∧ q < b₁
        · rw [ite_eq_left hq, ite_eq_left hq,
            dite_eq_left ⟨by dsimp [b₁] at hq; omega, by dsimp [b₁] at hq; omega, by omega⟩, hgB']
          dsimp only; rw [ite_eq_left (by omega)]; exact congrArg out.xBar (by omega)
        · rw [ite_eq_right hq, ite_eq_right hq]
      · by_cases hq : p ≤ q ∧ q < b₁
        · rw [ite_eq_left hq, ite_eq_left hq,
            dite_eq_left ⟨by dsimp [b₁] at hq; omega, by dsimp [b₁] at hq; omega, by omega⟩, hg']
          dsimp only; rw [ite_eq_left (by omega)]; exact congrArg out.x (by omega)
        · rw [ite_eq_right hq, ite_eq_right hq]
    let tailMat := rangeProdDesc 1 (p + 1) B.lowerFactor * B.diagFactor *
      rangeProdAsc 1 m B.upperFactor
    have htail_zero : ∀ (r : Fin n) (c : Fin m), m + p ≤ (r : ℕ) → tailMat r c = 0 :=
      fun r c hr ↦ B.lowerProd_diag_upperProd_eq_zero_of_ge p hr c
    have htrunc :
        bilow n p b₂ out.xBar out.x * tailMat = bilow n p b₁ out.xBar out.x * tailMat := by
      ext i j; rw [bilow_mul_apply, bilow_mul_apply]; congr 1
      · by_cases hi : m + p ≤ (i : ℕ)
        · rw [htail_zero i j hi, mul_zero, mul_zero]
        · simp [show ((i : ℕ) < b₂) ↔ ((i : ℕ) < b₁) by dsimp [b₁, b₂]; omega]
      · by_cases h0 : 0 < (i : ℕ)
        · rw [dite_eq_left h0, dite_eq_left h0]; by_cases hi1 : m + p ≤ (i : ℕ) - 1
          · rw [htail_zero ⟨(i : ℕ) - 1, by omega⟩ j (by dsimp; omega), mul_zero, mul_zero]
          · simp [show ((i : ℕ) - 1 < b₂) ↔ ((i : ℕ) - 1 < b₁) by
              have := i.2; dsimp [b₁, b₂]; omega]
        · rw [dite_eq_right h0, dite_eq_right h0]
    have hB'_lo : rangeProdDesc 1 (p + 1) B'.lowerFactor = rangeProdDesc 1 (p + 1) B.lowerFactor :=
      rangeProdDesc_congr fun k hk1 _ ↦ lowerFactor_congr_band hk1
        (fun i j _ ↦ by rw [hgB', ite_eq_right (by omega), ite_eq_right (by omega)])
        (fun i j _ ↦ by rw [hg', ite_eq_right (by omega), ite_eq_right (by omega)])
    have hB'_D : B'.diagFactor = B.diagFactor := diagFactor_congr_band fun i j _ ↦ by
      rw [hg', ite_eq_right (by omega), ite_eq_right (by omega)]
    have hB'_U : rangeProdAsc 1 m B'.upperFactor = rangeProdAsc 1 m B.upperFactor :=
      rangeProdAsc_congr fun l hl1 _ ↦ upperFactor_congr_band hl1
        (fun i j _ ↦ by rw [hgB', ite_eq_right (by omega), ite_eq_right (by omega)])
        (fun i j _ ↦ by rw [hg', ite_eq_right (by omega), ite_eq_right (by omega)])
    have hchi := hcomm_hi (n - min n (p + 3)) (by omega)
    rw [show min n (p + 3) + (n - min n (p + 3)) = n by omega] at hchi
    have hsplit : ∀ F : ℕ → Matrix (Fin n) (Fin n) R, rangeProdDesc 1 n F =
        rangeProdDesc (min n (p + 3)) n F * rangeProdDesc (p + 2) (min n (p + 3)) F *
          F (p + 1) * rangeProdDesc 1 (p + 1) F := fun F ↦ by
      rw [← rangeProdDesc_mul_rangeProdDesc (by omega : 1 ≤ min n (p + 3)) (by omega) F,
        ← rangeProdDesc_mul_rangeProdDesc (by omega : 1 ≤ p + 2) (by omega) F,
        rangeProdDesc_succ_right (by omega : 1 ≤ p + 1)]; simp only [Matrix.mul_assoc]
    rw [BDRep.eval_def, BDRep.eval_def, hsplit B.lowerFactor, hsplit B'.lowerFactor,
      hB'_lo, hB'_D, hB'_U, hB'2, hB'1]
    calc rangeProdDesc (min n (p + 3)) n B'.lowerFactor * bilow n (p + 1) b₂ out.yBar out.y *
            bilow n p b₁ out.xBar out.x * rangeProdDesc 1 (p + 1) B.lowerFactor * B.diagFactor *
            rangeProdAsc 1 m B.upperFactor
        = (rangeProdDesc (min n (p + 3)) n B'.lowerFactor * bilow n (p + 1) b₂ out.yBar out.y) *
            (bilow n p b₁ out.xBar out.x * tailMat) := by dsimp [tailMat]; simp [Matrix.mul_assoc]
      _ = rangeProdDesc (min n (p + 3)) n B'.lowerFactor *
            (bilow n (p + 1) b₂ out.yBar out.y * bilow n p b₂ out.xBar out.x) * tailMat := by
          rw [← htrunc]; simp [Matrix.mul_assoc]
      _ = rangeProdDesc (min n (p + 3)) n B'.lowerFactor *
            (elemLow n p u₀ w * rangeProdDesc (p + 2) (min n (p + 3)) B.lowerFactor *
              B.lowerFactor (p + 1)) * tailMat := by
          rw [← hLL, ← hmerge, ← hL1_in, Matrix.mul_assoc (elemLow n p u₀ w)]
      _ = elemLow n p u₀ w * (rangeProdDesc (min n (p + 3)) n B.lowerFactor *
            rangeProdDesc (p + 2) (min n (p + 3)) B.lowerFactor * B.lowerFactor (p + 1) *
            rangeProdDesc 1 (p + 1) B.lowerFactor * B.diagFactor *
            rangeProdAsc 1 m B.upperFactor) := by
          dsimp [tailMat]
          rw [← Matrix.mul_assoc (rangeProdDesc (min n (p + 3)) n B'.lowerFactor),
            ← Matrix.mul_assoc (rangeProdDesc (min n (p + 3)) n B'.lowerFactor), ← hchi]
          simp [Matrix.mul_assoc]
/-- Local $O(m)$ subtraction-free left-multiplication of `B : BDRep n m R` by the elementary
lower bidiagonal matrix `elemLow n p u v`. -/
def leftMulElemLowBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) (B : BDRep n m R) : BDRep n m R :=
  if n ≤ p + 1 then leftMulElemUppBD p u 0 B
  else if u ≠ 0 then leftMulUnitElemLowBD p 1 (v / u) (leftMulElemUppBD p u 0 B)
  else if v ≠ 0 then leftMulUnitElemLowBD p 0 1 (leftMulElemUppBD p v 0 B)
  else leftMulElemUppBD p 0 0 B
/-- Unit-normalization preservation of `leftMulElemLowBD`. -/
theorem leftMulElemLowBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (leftMulElemLowBD p u v B).IsUnitNormalized := by
  dsimp [leftMulElemLowBD]; by_cases hnp : n ≤ p + 1
  · rw [ite_eq_left hnp]; exact leftMulElemUppBD_isUnitNormalized p u 0 hB
  · rw [ite_eq_right hnp]; by_cases hu0 : u ≠ 0
    · rw [ite_eq_left hu0]
      exact leftMulUnitElemLowBD_isUnitNormalized p (Or.inr rfl) _
        (leftMulElemUppBD_isUnitNormalized p u 0 hB)
    · rw [ite_eq_right hu0]; by_cases hv0 : v ≠ 0
      · rw [ite_eq_left hv0]
        exact leftMulUnitElemLowBD_isUnitNormalized p (Or.inl rfl) _
          (leftMulElemUppBD_isUnitNormalized p v 0 hB)
      · rw [ite_eq_right hv0]; exact leftMulElemUppBD_isUnitNormalized p 0 0 hB
private theorem leftMulElemLowBD_nonneg_and_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulElemLowBD p u v B).IsNonneg ∧
      (leftMulElemLowBD p u v B).eval = elemLow n p u v * B.eval := by
  dsimp [leftMulElemLowBD]; by_cases hnp : n ≤ p + 1
  · rw [ite_eq_left hnp, elemLow_eq_elemUpp_of_le hnp]
    exact leftMulElemUppBD_nonneg_and_eval p hu le_rfl hB
  · rw [ite_eq_right hnp]; by_cases hu0 : u ≠ 0
    · rw [ite_eq_left hu0]
      obtain ⟨h1_nn, h1_ev⟩ := leftMulElemUppBD_nonneg_and_eval p hu le_rfl hB
      obtain ⟨h2_nn, h2_ev⟩ :=
        leftMulUnitElemLowBD_nonneg_and_eval p zero_le_one (div_nonneg hv hu) h1_nn
      exact ⟨h2_nn, by rw [h2_ev, h1_ev, ← Matrix.mul_assoc, elemLow_mul_elemUpp_zero, one_mul,
        div_mul_cancel₀ _ hu0]⟩
    · rw [ite_eq_right hu0]; have hu_eq : u = 0 := not_not.mp hu0; subst hu_eq
      by_cases hv0 : v ≠ 0
      · rw [ite_eq_left hv0]
        obtain ⟨h1_nn, h1_ev⟩ := leftMulElemUppBD_nonneg_and_eval p hv le_rfl hB
        obtain ⟨h2_nn, h2_ev⟩ := leftMulUnitElemLowBD_nonneg_and_eval p le_rfl zero_le_one h1_nn
        exact ⟨h2_nn, by rw [h2_ev, h1_ev, ← Matrix.mul_assoc, elemLow_mul_elemUpp_zero, zero_mul,
          one_mul]⟩
      · rw [ite_eq_right hv0]; have hv_eq : v = 0 := not_not.mp hv0; subst hv_eq
        rw [elemLow_zero_eq_elemUpp_zero]; exact leftMulElemUppBD_nonneg_and_eval p le_rfl le_rfl hB
/-- Nonnegativity preservation of `leftMulElemLowBD`. -/
theorem leftMulElemLowBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulElemLowBD p u v B).IsNonneg := (leftMulElemLowBD_nonneg_and_eval p hu hv hB).1
/-- Matrix evaluation identity for `leftMulElemLowBD`. -/
theorem leftMulElemLowBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulElemLowBD p u v B).eval = elemLow n p u v * B.eval :=
  (leftMulElemLowBD_nonneg_and_eval p hu hv hB).2

end LeftMulElemLow

/-! ### 4. Range-indexed and right-multiplication bidiagonal updates -/

section RangeAndRightWrappers

private def foldBiuppAux {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a : ℕ) (yBar y : ℕ → R) : ℕ → BDRep n m R → BDRep n m R
  | 0, B => B
  | d + 1, B => leftMulElemUppBD (a + d) (yBar (a + d)) (y (a + d)) (foldBiuppAux a yBar y d B)
/-- Subtraction-free left-multiplication of `B : BDRep n m R` by `biupp n a b yBar y` via
sequential elementary upper updates over `a ≤ p < min b n`. -/
def leftMulBiuppBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (yBar y : ℕ → R) (B : BDRep n m R) : BDRep n m R :=
  foldBiuppAux a yBar y (min b n - a) B
/-- Unit-normalization preservation of `leftMulBiuppBD`. -/
theorem leftMulBiuppBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (yBar y : ℕ → R) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (leftMulBiuppBD a b yBar y B).IsUnitNormalized := by
  dsimp [leftMulBiuppBD]; generalize min b n - a = d
  induction d with
  | zero => exact hB
  | succ _ ih => exact leftMulElemUppBD_isUnitNormalized _ _ _ ih
private theorem foldBiuppAux_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : ℕ) {yBar y : ℕ → R} {B : BDRep n m R} (hB : B.IsNonneg) :
    ∀ d, (∀ p, a ≤ p → p < a + d → 0 ≤ yBar p) → (∀ p, a ≤ p → p < a + d → 0 ≤ y p) →
      (foldBiuppAux a yBar y d B).IsNonneg ∧ (foldBiuppAux a yBar y d B).eval =
        rangeProdDesc a (a + d) (fun p ↦ elemUpp n p (yBar p) (y p)) * B.eval
  | 0, _, _ => ⟨hB, by simp [foldBiuppAux]⟩
  | d + 1, hyBar, hy => by
    obtain ⟨hd_nn, hd_ev⟩ := foldBiuppAux_spec a hB d
      (fun p h1 _ ↦ hyBar p h1 (by omega)) (fun p h1 _ ↦ hy p h1 (by omega))
    have hu := hyBar (a + d) (Nat.le_add_right a d) (by omega)
    have hv := hy (a + d) (Nat.le_add_right a d) (by omega)
    refine ⟨leftMulElemUppBD_isNonneg _ hu hv hd_nn, ?_⟩; dsimp [foldBiuppAux]
    rw [leftMulElemUppBD_eval _ hu hv hd_nn, hd_ev, Nat.add_succ,
      rangeProdDesc_succ_right (Nat.le_add_right a d), Matrix.mul_assoc]
/-- Nonnegativity preservation of `leftMulBiuppBD`. -/
theorem leftMulBiuppBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : ℕ) {yBar y : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < b → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p < b → 0 ≤ y p)
    {B : BDRep n m R} (hB : B.IsNonneg) : (leftMulBiuppBD a b yBar y B).IsNonneg :=
  (foldBiuppAux_spec a hB (min b n - a)
    (fun p h1 _ ↦ hyBar p h1 (by omega)) (fun p h1 _ ↦ hy p h1 (by omega))).1
/-- Matrix evaluation identity for `leftMulBiuppBD`. -/
theorem leftMulBiuppBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : ℕ) {yBar y : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < b → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p < b → 0 ≤ y p)
    {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulBiuppBD a b yBar y B).eval = biupp n a b yBar y * B.eval := by
  dsimp [leftMulBiuppBD]; rw [← biupp_min_dim, biupp_eq_rangeProdDesc]
  rcases le_or_gt (min b n) a with hle | _
  · rw [Nat.sub_eq_zero_of_le hle, rangeProdDesc_of_le hle, Matrix.one_mul]; rfl
  · have h := (foldBiuppAux_spec a hB (min b n - a)
      (fun p h1 _ ↦ hyBar p h1 (by omega)) (fun p h1 _ ↦ hy p h1 (by omega))).2
    rwa [show a + (min b n - a) = min b n by omega] at h
private def foldBilowAux {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : ℕ) (xBar x : ℕ → R) : ℕ → BDRep n m R → BDRep n m R
  | 0, B => B
  | d + 1, B =>
    let p := c - (d + 1); leftMulElemLowBD p (xBar p) (x p) (foldBilowAux c xBar x d B)
/-- Subtraction-free left-multiplication of `B : BDRep n m R` by `bilow n a b xBar x` via
sequential elementary lower updates descending from `min b n - 1` down to `a`. -/
def leftMulBilowBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (xBar x : ℕ → R) (B : BDRep n m R) : BDRep n m R :=
  foldBilowAux (min b n) xBar x (min b n - a) B
/-- Unit-normalization preservation of `leftMulBilowBD`. -/
theorem leftMulBilowBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (xBar x : ℕ → R) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (leftMulBilowBD a b xBar x B).IsUnitNormalized := by
  dsimp [leftMulBilowBD]; generalize min b n - a = d
  induction d with
  | zero => exact hB
  | succ _ ih => exact leftMulElemLowBD_isUnitNormalized _ _ _ ih
private theorem foldBilowAux_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : ℕ) {xBar x : ℕ → R} {B : BDRep n m R} (hB : B.IsNonneg) :
    ∀ d ≤ c, (∀ p, c - d ≤ p → p < c → 0 ≤ xBar p) → (∀ p, c - d ≤ p → p < c → 0 ≤ x p) →
      (foldBilowAux c xBar x d B).IsNonneg ∧ (foldBilowAux c xBar x d B).eval =
        rangeProdAsc (c - d) c (fun p ↦ elemLow n p (xBar p) (x p)) * B.eval
  | 0, _, _, _ => ⟨hB, by simp [foldBilowAux]⟩
  | d + 1, hdc, hxBar, hx => by
    obtain ⟨hd_nn, hd_ev⟩ := foldBilowAux_spec c hB d (by omega)
      (fun p _ h2 ↦ hxBar p (by omega) h2) (fun p _ h2 ↦ hx p (by omega) h2)
    have hu := hxBar (c - (d + 1)) le_rfl (by omega)
    have hv := hx (c - (d + 1)) le_rfl (by omega)
    refine ⟨leftMulElemLowBD_isNonneg _ hu hv hd_nn, ?_⟩; dsimp [foldBilowAux]
    rw [leftMulElemLowBD_eval _ hu hv hd_nn, hd_ev,
      rangeProdAsc_succ_left (by omega : c - (d + 1) < c),
      show c - (d + 1) + 1 = c - d by omega, Matrix.mul_assoc]
/-- Nonnegativity preservation of `leftMulBilowBD`. -/
theorem leftMulBilowBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : ℕ) {xBar x : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < b → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p < b → 0 ≤ x p)
    {B : BDRep n m R} (hB : B.IsNonneg) : (leftMulBilowBD a b xBar x B).IsNonneg :=
  (foldBilowAux_spec (min b n) hB (min b n - a) (Nat.sub_le _ _)
    (fun p _ _ ↦ hxBar p (by omega) (by omega)) (fun p _ _ ↦ hx p (by omega) (by omega))).1
/-- Matrix evaluation identity for `leftMulBilowBD`. -/
theorem leftMulBilowBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : ℕ) {xBar x : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < b → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p < b → 0 ≤ x p)
    {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulBilowBD a b xBar x B).eval = bilow n a b xBar x * B.eval := by
  dsimp [leftMulBilowBD]; rw [← bilow_min_dim, bilow_eq_rangeProdAsc]
  rcases le_or_gt (min b n) a with hle | _
  · rw [Nat.sub_eq_zero_of_le hle, rangeProdAsc_of_le hle, Matrix.one_mul]; rfl
  · have h := (foldBilowAux_spec (min b n) hB (min b n - a) (Nat.sub_le _ _)
      (fun p _ _ ↦ hxBar p (by omega) (by omega)) (fun p _ _ ↦ hx p (by omega) (by omega))).2
    rwa [show min b n - (min b n - a) = a by omega] at h
/-- Local $O(n)$ subtraction-free right-multiplication of `B : BDRep n m R` by `elemLow m p u v`. -/
def rightMulElemLowBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) (B : BDRep n m R) : BDRep n m R :=
  (leftMulElemUppBD p u v B.transpose).transpose
/-- Unit-normalization preservation of `rightMulElemLowBD`. -/
theorem rightMulElemLowBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (rightMulElemLowBD p u v B).IsUnitNormalized := BDRep.isUnitNormalized_transpose_iff.mpr
  (leftMulElemUppBD_isUnitNormalized p u v (BDRep.isUnitNormalized_transpose_iff.mpr hB))
/-- Nonnegativity preservation of `rightMulElemLowBD`. -/
theorem rightMulElemLowBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (rightMulElemLowBD p u v B).IsNonneg := BDRep.isNonneg_transpose_iff.mpr
  (leftMulElemUppBD_isNonneg p hu hv (BDRep.isNonneg_transpose_iff.mpr hB))
/-- Matrix evaluation identity for `rightMulElemLowBD`. -/
theorem rightMulElemLowBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (rightMulElemLowBD p u v B).eval = B.eval * elemLow m p u v := by
  rw [rightMulElemLowBD, BDRep.transpose_eval,
    leftMulElemUppBD_eval p hu hv (BDRep.isNonneg_transpose_iff.mpr hB),
    BDRep.transpose_eval, Matrix.transpose_mul, Matrix.transpose_transpose, transpose_elemUpp]
/-- Local $O(n)$ subtraction-free right-multiplication of `B : BDRep n m R` by `elemUpp m p u v`. -/
def rightMulElemUppBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) (B : BDRep n m R) : BDRep n m R :=
  (leftMulElemLowBD p u v B.transpose).transpose
/-- Unit-normalization preservation of `rightMulElemUppBD`. -/
theorem rightMulElemUppBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (rightMulElemUppBD p u v B).IsUnitNormalized := BDRep.isUnitNormalized_transpose_iff.mpr
  (leftMulElemLowBD_isUnitNormalized p u v (BDRep.isUnitNormalized_transpose_iff.mpr hB))
/-- Nonnegativity preservation of `rightMulElemUppBD`. -/
theorem rightMulElemUppBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (rightMulElemUppBD p u v B).IsNonneg := BDRep.isNonneg_transpose_iff.mpr
  (leftMulElemLowBD_isNonneg p hu hv (BDRep.isNonneg_transpose_iff.mpr hB))
/-- Matrix evaluation identity for `rightMulElemUppBD`. -/
theorem rightMulElemUppBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (rightMulElemUppBD p u v B).eval = B.eval * elemUpp m p u v := by
  rw [rightMulElemUppBD, BDRep.transpose_eval,
    leftMulElemLowBD_eval p hu hv (BDRep.isNonneg_transpose_iff.mpr hB),
    BDRep.transpose_eval, Matrix.transpose_mul, Matrix.transpose_transpose, transpose_elemLow]
/-- Subtraction-free right-multiplication of `B : BDRep n m R` by `bilow m a b xBar x`. -/
def rightMulBilowBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (xBar x : ℕ → R) (B : BDRep n m R) : BDRep n m R :=
  (leftMulBiuppBD a b xBar x B.transpose).transpose
/-- Unit-normalization preservation of `rightMulBilowBD`. -/
theorem rightMulBilowBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (xBar x : ℕ → R) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (rightMulBilowBD a b xBar x B).IsUnitNormalized := BDRep.isUnitNormalized_transpose_iff.mpr
  (leftMulBiuppBD_isUnitNormalized a b xBar x (BDRep.isUnitNormalized_transpose_iff.mpr hB))
/-- Nonnegativity preservation of `rightMulBilowBD`. -/
theorem rightMulBilowBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : ℕ) {xBar x : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < b → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p < b → 0 ≤ x p)
    {B : BDRep n m R} (hB : B.IsNonneg) : (rightMulBilowBD a b xBar x B).IsNonneg :=
  BDRep.isNonneg_transpose_iff.mpr
    (leftMulBiuppBD_isNonneg a b hxBar hx (BDRep.isNonneg_transpose_iff.mpr hB))
/-- Matrix evaluation identity for `rightMulBilowBD`. -/
theorem rightMulBilowBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : ℕ) {xBar x : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < b → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p < b → 0 ≤ x p)
    {B : BDRep n m R} (hB : B.IsNonneg) :
    (rightMulBilowBD a b xBar x B).eval = B.eval * bilow m a b xBar x := by
  rw [rightMulBilowBD, BDRep.transpose_eval,
    leftMulBiuppBD_eval a b hxBar hx (BDRep.isNonneg_transpose_iff.mpr hB),
    BDRep.transpose_eval, Matrix.transpose_mul, Matrix.transpose_transpose, transpose_biupp]
/-- Subtraction-free right-multiplication of `B : BDRep n m R` by `biupp m a b yBar y`. -/
def rightMulBiuppBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (yBar y : ℕ → R) (B : BDRep n m R) : BDRep n m R :=
  (leftMulBilowBD a b yBar y B.transpose).transpose
/-- Unit-normalization preservation of `rightMulBiuppBD`. -/
theorem rightMulBiuppBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (yBar y : ℕ → R) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (rightMulBiuppBD a b yBar y B).IsUnitNormalized := BDRep.isUnitNormalized_transpose_iff.mpr
  (leftMulBilowBD_isUnitNormalized a b yBar y (BDRep.isUnitNormalized_transpose_iff.mpr hB))
/-- Nonnegativity preservation of `rightMulBiuppBD`. -/
theorem rightMulBiuppBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : ℕ) {yBar y : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < b → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p < b → 0 ≤ y p)
    {B : BDRep n m R} (hB : B.IsNonneg) : (rightMulBiuppBD a b yBar y B).IsNonneg :=
  BDRep.isNonneg_transpose_iff.mpr
    (leftMulBilowBD_isNonneg a b hyBar hy (BDRep.isNonneg_transpose_iff.mpr hB))
/-- Matrix evaluation identity for `rightMulBiuppBD`. -/
theorem rightMulBiuppBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : ℕ) {yBar y : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < b → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p < b → 0 ≤ y p)
    {B : BDRep n m R} (hB : B.IsNonneg) :
    (rightMulBiuppBD a b yBar y B).eval = B.eval * biupp m a b yBar y := by
  rw [rightMulBiuppBD, BDRep.transpose_eval,
    leftMulBilowBD_eval a b hyBar hy (BDRep.isNonneg_transpose_iff.mpr hB),
    BDRep.transpose_eval, Matrix.transpose_mul, Matrix.transpose_transpose, transpose_bilow]

/-- Rows strictly above `a` (`(i : ℕ) < a`) are unchanged by `leftMulBiuppBD a b yBar y B`. -/
theorem leftMulBiuppBD_row_eq_of_lt {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (yBar y : ℕ → R) (B : BDRep n m R) {i : Fin n} (hi : (i : ℕ) < a) (j : Fin m) :
    (leftMulBiuppBD a b yBar y B).gBar i j = B.gBar i j ∧
      (leftMulBiuppBD a b yBar y B).g i j = B.g i j := by
  dsimp [leftMulBiuppBD]; generalize min b n - a = d
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := leftMulElemUppBD_row_eq_of_lt (a + d) (yBar (a + d)) (y (a + d))
      (foldBiuppAux a yBar y d B) (show (i : ℕ) < a + d by omega) j
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

/-- First-column `{1, 0}` subdiagonal entries are preserved by `leftMulBiuppBD a b yBar y B`. -/
theorem leftMulBiuppBD_firstCol_subdiag {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (yBar y : ℕ → R) {B : BDRep n m R}
    (hcol : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) (hi : 1 ≤ (i : ℕ)) :
    (leftMulBiuppBD a b yBar y B).gBar i j = 1 ∧ (leftMulBiuppBD a b yBar y B).g i j = 0 := by
  dsimp [leftMulBiuppBD]; generalize min b n - a = d
  induction d generalizing i j with
  | zero => exact hcol i j hj hi
  | succ d ih =>
    exact leftMulElemUppBD_firstCol_subdiag (a + d) (yBar (a + d)) (y (a + d))
      (fun r c hc hr ↦ ih r c hc hr) i j hj hi

/-- Columns strictly left of `p` (`(j : ℕ) < p`) are unchanged by `rightMulElemLowBD p u v B`. -/
theorem rightMulElemLowBD_col_eq_of_lt {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) (B : BDRep n m R) (i : Fin n) {j : Fin m} (hj : (j : ℕ) < p) :
    (rightMulElemLowBD p u v B).gBar i j = B.gBar i j ∧
      (rightMulElemLowBD p u v B).g i j = B.g i j :=
  leftMulElemUppBD_row_eq_of_lt p u v B.transpose hj i

/-- Columns strictly left of `a` (`(j : ℕ) < a`) are unchanged by
`rightMulBilowBD a b xBar x B`. -/
theorem rightMulBilowBD_col_eq_of_lt {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (xBar x : ℕ → R) (B : BDRep n m R) (i : Fin n) {j : Fin m} (hj : (j : ℕ) < a) :
    (rightMulBilowBD a b xBar x B).gBar i j = B.gBar i j ∧
      (rightMulBilowBD a b xBar x B).g i j = B.g i j :=
  leftMulBiuppBD_row_eq_of_lt a b xBar x B.transpose hj i

/-- First-column `gBar` entries at rows `(i : ℕ) ≤ a` are unchanged by
`leftMulBiuppBD a b yBar y B`. -/
theorem leftMulBiuppBD_firstCol_gBar_eq_of_le {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (yBar y : ℕ → R) (B : BDRep n m R) {i : Fin n} (hi : (i : ℕ) ≤ a)
    {j : Fin m} (hj : (j : ℕ) = 0) :
    (leftMulBiuppBD a b yBar y B).gBar i j = B.gBar i j := by
  dsimp [leftMulBiuppBD]; generalize min b n - a = d
  induction d with
  | zero => rfl
  | succ d ih =>
    exact (leftMulElemUppBD_firstCol_gBar_eq_of_le (a + d) (yBar (a + d)) (y (a + d))
      (foldBiuppAux a yBar y d B) (by omega) hj).trans ih

/-- If `a + 1 < min b n` and all first-column `gBar` entries at rows `a + 2 ≤ (i : ℕ)` equal `1`,
then `leftMulBiuppBD a b 0 1 B` makes all first-column `gBar` entries at rows `a + 1 ≤ (i : ℕ)`
equal `1`. -/
theorem leftMulBiuppBD_zero_one_firstCol_tail {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (a b : ℕ) (hab : a + 1 < min b n) {B : BDRep n m R}
    (htail : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → a + 2 ≤ (i : ℕ) → B.gBar i j = 1)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) (hi : a + 1 ≤ (i : ℕ)) :
    (leftMulBiuppBD a b (fun _ ↦ 0) (fun _ ↦ 1) B).gBar i j = 1 := by
  have aux : ∀ d : ℕ, ∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → a + 1 ≤ (r : ℕ) →
      (foldBiuppAux a (fun _ ↦ 0) (fun _ ↦ 1) (d + 1) B).gBar r c = 1 := by
    intro d; induction d with
    | zero =>
      intro r c hc hr
      exact leftMulElemUppBD_zero_one_firstCol_tail a htail r c hc hr
    | succ d ih =>
      intro r c hc hr
      set M := foldBiuppAux a (fun _ ↦ 0) (fun _ ↦ 1) (d + 1) B
      by_cases hrq : (r : ℕ) ≤ a + (d + 1)
      · exact (leftMulElemUppBD_firstCol_gBar_eq_of_le (a + (d + 1)) 0 1 M hrq hc).trans
          (ih r c hc hr)
      · exact leftMulElemUppBD_zero_one_firstCol_tail (a + (d + 1))
          (fun u v hv hu ↦ ih u v hv (by omega)) r c hc (by omega)
  dsimp [leftMulBiuppBD]
  rw [show min b n - a = (min b n - a - 1) + 1 by omega]
  exact aux (min b n - a - 1) i j hj hi

end RangeAndRightWrappers

end Papers.arxiv_2510_10502
