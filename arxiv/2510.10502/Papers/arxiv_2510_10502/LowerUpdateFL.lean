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

public import Papers.arxiv_2510_10502.PassThroughUULLFL

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Floating-Point Elementary Lower Updates on Condensed Representations

This module formalizes the local $O(m)$ subtraction-free floating-point left elementary lower
updates (`leftMulUnitElemLowBDFL`, `leftMulElemLowBDFL`) on condensed representations
`BDRep n m ℝ` for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.leftMulUnitElemLowBDFL`,
  `Papers.arxiv_2510_10502.leftMulElemLowBDFL`: local $O(m)$ floating-point left elementary
  lower updates on `BDRep n m ℝ` preserving unit-normalization, nonnegativity, positive scaling,
  rows `< p`, and $O(m\mu)$ compound-minor accuracy.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{pt1}`, lines 420–456) and Section 4.3 (`\label{er1}`, line 853).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

noncomputable section

private lemma zero_le_unit_low {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a := by
  rcases ha with rfl | rfl; exacts [le_rfl, zero_le_one]

private def lowSlotBar {n m : ℕ} (B : BDRep n m ℝ) (k q : ℕ) : ℝ :=
  if hq : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1 then B.gBar ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩
  else 1

private def lowSlotOff {n m : ℕ} (B : BDRep n m ℝ) (k q : ℕ) : ℝ :=
  if hq : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1 then B.g ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩
  else 0

private lemma lowSlot_nonneg {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsNonneg) {k : ℕ} (hk : 1 ≤ k)
    (q : ℕ) : 0 ≤ lowSlotBar B k q ∧ 0 ≤ lowSlotOff B k q :=
  ⟨by dsimp [lowSlotBar]; split_ifs with hq
      exacts [hB.1 ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ (by
        change (q + 1 : ℕ) ≠ q + 1 - k; have := hq.2.2; exact fun h ↦ by omega), zero_le_one],
   by dsimp [lowSlotOff]; split_ifs with hq; exacts [hB.2 _ _, le_rfl]⟩

/-! ### 1. Local $O(m)$ floating-point unit-diagonal elementary lower update -/

section LeftMulUnitElemLowFL

/-- Local $O(m)$ floating-point left-multiplication of `B : BDRep n m ℝ` by a unit-diagonal
elementary lower bidiagonal matrix `elemLow n p u₀ w` (`u₀ ∈ {0, 1}`). -/
def leftMulUnitElemLowBDFL {n m : ℕ} (p : ℕ) (u₀ w : ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  if n ≤ p + 1 then leftMulElemUppBDFL p u₀ 0 B ρ
  else
    let out := passThroughLLFL n p
      (fun q ↦ if q = p then u₀ else lowSlotBar B (p + 2) q)
      (fun q ↦ if q = p then w else lowSlotOff B (p + 2) q)
      (lowSlotBar B (p + 1)) (lowSlotOff B (p + 1)) ρ
    { gBar := of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = (j : ℕ) + (p + 1) then out.xBar ((j : ℕ) + p)
        else if (i : ℕ) = (j : ℕ) + (p + 2) then out.yBar ((j : ℕ) + (p + 1)) else B.gBar i j
      g := of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = (j : ℕ) + (p + 1) then out.x ((j : ℕ) + p)
        else if (i : ℕ) = (j : ℕ) + (p + 2) then out.y ((j : ℕ) + (p + 1)) else B.g i j }

theorem leftMulUnitElemLowBDFL_isUnitNormalized {n m : ℕ} (p : ℕ) {u₀ : ℝ}
    (hu₀ : u₀ = 0 ∨ u₀ = 1) (w : ℝ) {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (leftMulUnitElemLowBDFL p u₀ w B ρ).IsUnitNormalized := by
  dsimp [leftMulUnitElemLowBDFL]; split_ifs with hnp
  · exact leftMulElemUppBDFL_isUnitNormalized p u₀ 0 hB ρ
  · have hslot : ∀ k, 1 ≤ k → ∀ q, lowSlotBar B k q = 0 ∨ lowSlotBar B k q = 1 :=
      fun k _ q ↦ by dsimp [lowSlotBar]; split_ifs; exacts [hB _ _ (by dsimp; omega), Or.inr rfl]
    obtain ⟨hx_u, hy_u⟩ := passThroughLLFL_unit_of_unit n p
      (fun q ↦ if q = p then u₀ else lowSlotBar B (p + 2) q)
      (fun q ↦ if q = p then w else lowSlotOff B (p + 2) q)
      (lowSlotBar B (p + 1)) (lowSlotOff B (p + 1))
      (fun q ↦ by split_ifs; exacts [hu₀, hslot (p + 2) (by omega) q]) (hslot (p + 1) (by omega)) ρ
    intro i j hij; dsimp only [Matrix.of_apply]; split_ifs; exacts [hx_u _, hy_u _, hB i j hij]

private lemma leftMulUnitElemLowBDFL_minor_step {n m : ℕ} (p : ℕ) (hnp : ¬ n ≤ p + 1)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {u₀ w : ℝ} (hu₀ : 0 ≤ u₀) (hw : 0 ≤ w)
    {B : BDRep n m ℝ} (hB : B.IsNonneg) (out : PassThroughUUOut ℝ) (res : BDRep n m ℝ)
    (hres_nn : res.IsNonneg)
    (hgB : ∀ i j, res.gBar i j =
      if (i : ℕ) = (j : ℕ) + (p + 1) then out.xBar ((j : ℕ) + p)
      else if (i : ℕ) = (j : ℕ) + (p + 2) then out.yBar ((j : ℕ) + (p + 1)) else B.gBar i j)
    (hg : ∀ i j, res.g i j =
      if (i : ℕ) = (j : ℕ) + (p + 1) then out.x ((j : ℕ) + p)
      else if (i : ℕ) = (j : ℕ) + (p + 2) then out.y ((j : ℕ) + (p + 1)) else B.g i j)
    (hP : HasRelMinorPerturb (stepRelBound (14 * (min (n - 1) (m + p + 1) - p)) μ)
      (bilow n p (min (n - 1) (m + p + 1))
          (fun q ↦ if q = p then u₀ else lowSlotBar B (p + 2) q)
          (fun q ↦ if q = p then w else lowSlotOff B (p + 2) q) *
        bilow n p (min (n - 1) (m + p + 1)) (lowSlotBar B (p + 1)) (lowSlotOff B (p + 1)))
      (bilow n (p + 1) (min (n - 1) (m + p + 1)) out.yBar out.y *
        bilow n p (min (n - 1) (m + p + 1)) out.xBar out.x)) :
    HasRelMinorPerturb (stepRelBound (60 * (m + 1)) μ) (elemLow n p u₀ w * B.eval) res.eval := by
  have hp1 : p + 1 < n := by omega
  let b₁ := min (n - 1) (m + p); let b₂ := min (n - 1) (m + p + 1)
  let mBar : ℕ → ℝ := fun q ↦ if q = p then u₀ else lowSlotBar B (p + 2) q
  let mOff : ℕ → ℝ := fun q ↦ if q = p then w else lowSlotOff B (p + 2) q
  have hcomm_hi : ∀ d, min n (p + 3) + d ≤ n →
      elemLow n p u₀ w * rangeProdDesc (min n (p + 3)) (min n (p + 3) + d) B.lowerFactor =
        rangeProdDesc (min n (p + 3)) (min n (p + 3) + d) res.lowerFactor * elemLow n p u₀ w := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hdn; let c := min n (p + 3) + d
      have hc_eq : res.lowerFactor c = B.lowerFactor c := lowerFactor_congr_band (by omega)
        (fun i j _ ↦ by
          rw [hgB, ite_eq_right (by dsimp [c] at *; omega),
            ite_eq_right (by dsimp [c] at *; omega)])
        (fun i j _ ↦ by
          rw [hg, ite_eq_right (by dsimp [c] at *; omega), ite_eq_right (by dsimp [c] at *; omega)])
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
          · rw [ite_eq_left hq, ite_eq_left hq]; dsimp [mBar, lowSlotBar]
            rw [ite_eq_right (by omega)]
          · rw [ite_eq_right hq, ite_eq_right hq]
        · by_cases hq : p + 1 ≤ q ∧ q < b₂
          · rw [ite_eq_left hq, ite_eq_left hq]; dsimp [mOff, lowSlotOff]
            rw [ite_eq_right (by omega)]
          · rw [ite_eq_right hq, ite_eq_right hq]
      rw [show min n (p + 3) = p + 3 by omega, rangeProdDesc_singleton, helem, hL2,
        bilow_mul_bilow n (Nat.le_succ p) (by dsimp [b₂]; omega)]
    · rw [show min n (p + 3) = p + 2 by omega, rangeProdDesc_of_le le_rfl, Matrix.mul_one,
        helem, show b₂ = p + 1 by dsimp [b₂]; omega]
  have hL1_in : B.lowerFactor (p + 1) =
      bilow n p b₂ (lowSlotBar B (p + 1)) (lowSlotOff B (p + 1)) := by
    rw [B.lowerFactor_eq_bilow_zero (by omega)]
    exact bilow_eq_bilow_of_outside_id n p b₂ fun q _ hout ↦ by
      have hnact : ¬ (q + 1 < n ∧ q + 1 - (p + 1) < m ∧ p + 1 ≤ q + 1) := by
        dsimp [b₂] at hout; omega
      exact ⟨dite_eq_right hnact, fun _ ↦ dite_eq_right hnact⟩
  have hres2 : rangeProdDesc (p + 2) (min n (p + 3)) res.lowerFactor =
      bilow n (p + 1) b₂ out.yBar out.y := by
    by_cases hp2 : p + 2 < n
    · rw [show min n (p + 3) = p + 3 by omega, rangeProdDesc_singleton, res.lowerFactor_def,
        show p + 2 - 1 = p + 1 by omega, show min (n - 1) (m + (p + 2) - 1) = b₂ by omega]
      refine bilow_congr_active (fun q _ ↦ ?_) (fun q _ ↦ ?_)
      · by_cases hq : p + 1 ≤ q ∧ q < b₂
        · rw [ite_eq_left hq, ite_eq_left hq,
            dite_eq_left ⟨by dsimp [b₂] at hq; omega, by dsimp [b₂] at hq; omega, by omega⟩, hgB]
          dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          exact congrArg out.yBar (by omega)
        · rw [ite_eq_right hq, ite_eq_right hq]
      · by_cases hq : p + 1 ≤ q ∧ q < b₂
        · rw [ite_eq_left hq, ite_eq_left hq,
            dite_eq_left ⟨by dsimp [b₂] at hq; omega, by dsimp [b₂] at hq; omega, by omega⟩, hg]
          dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          exact congrArg out.y (by omega)
        · rw [ite_eq_right hq, ite_eq_right hq]
    · rw [show min n (p + 3) = p + 2 by omega, rangeProdDesc_of_le le_rfl,
        show b₂ = p + 1 by dsimp [b₂]; omega, bilow_of_le n le_rfl]
  have hres1 : res.lowerFactor (p + 1) = bilow n p b₁ out.xBar out.x := by
    rw [res.lowerFactor_def, show p + 1 - 1 = p by omega,
      show min (n - 1) (m + (p + 1) - 1) = b₁ by omega]
    refine bilow_congr_active (fun q _ ↦ ?_) (fun q _ ↦ ?_)
    · by_cases hq : p ≤ q ∧ q < b₁
      · rw [ite_eq_left hq, ite_eq_left hq,
          dite_eq_left ⟨by dsimp [b₁] at hq; omega, by dsimp [b₁] at hq; omega, by omega⟩, hgB]
        dsimp only; rw [ite_eq_left (by omega)]; exact congrArg out.xBar (by omega)
      · rw [ite_eq_right hq, ite_eq_right hq]
    · by_cases hq : p ≤ q ∧ q < b₁
      · rw [ite_eq_left hq, ite_eq_left hq,
          dite_eq_left ⟨by dsimp [b₁] at hq; omega, by dsimp [b₁] at hq; omega, by omega⟩, hg]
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
  have hres_lo : rangeProdDesc 1 (p + 1) res.lowerFactor = rangeProdDesc 1 (p + 1) B.lowerFactor :=
    rangeProdDesc_congr fun k hk1 _ ↦ lowerFactor_congr_band hk1
      (fun i j _ ↦ by rw [hgB, ite_eq_right (by omega), ite_eq_right (by omega)])
      (fun i j _ ↦ by rw [hg, ite_eq_right (by omega), ite_eq_right (by omega)])
  have hres_D : res.diagFactor = B.diagFactor := diagFactor_congr_band fun i j _ ↦ by
    rw [hg, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hres_U : rangeProdAsc 1 m res.upperFactor = rangeProdAsc 1 m B.upperFactor :=
    rangeProdAsc_congr fun l hl1 _ ↦ upperFactor_congr_band hl1
      (fun i j _ ↦ by rw [hgB, ite_eq_right (by omega), ite_eq_right (by omega)])
      (fun i j _ ↦ by rw [hg, ite_eq_right (by omega), ite_eq_right (by omega)])
  have hchi := hcomm_hi (n - min n (p + 3)) (by omega)
  rw [show min n (p + 3) + (n - min n (p + 3)) = n by omega] at hchi
  have hsplit : ∀ F : ℕ → Matrix (Fin n) (Fin n) ℝ, rangeProdDesc 1 n F =
      rangeProdDesc (min n (p + 3)) n F * rangeProdDesc (p + 2) (min n (p + 3)) F *
        F (p + 1) * rangeProdDesc 1 (p + 1) F := fun F ↦ by
    rw [← rangeProdDesc_mul_rangeProdDesc (by omega : 1 ≤ min n (p + 3)) (by omega) F,
      ← rangeProdDesc_mul_rangeProdDesc (by omega : 1 ≤ p + 2) (by omega) F,
      rangeProdDesc_succ_right (by omega : 1 ≤ p + 1)]; simp only [Matrix.mul_assoc]
  have hcn_hi : (rangeProdDesc (min n (p + 3)) n res.lowerFactor).IsTotallyNonnegRect :=
    isTotallyNonnegRect_rangeProdDesc fun k hk1 _ ↦
      lowerFactor_isTotallyNonnegRect hres_nn (by omega)
  have hcn_mid :
      (bilow n p b₂ mBar mOff *
        bilow n p b₂ (lowSlotBar B (p + 1)) (lowSlotOff B (p + 1))).IsTotallyNonnegRect :=
    (isTotallyNonnegRect_bilow n p b₂ (fun q _ _ ↦ by dsimp [mBar]; split_ifs; exacts [hu₀,
      (lowSlot_nonneg hB (by omega) q).1])
      (fun q _ _ ↦ by dsimp [mOff]; split_ifs; exacts [hw, (lowSlot_nonneg hB (by omega) q).2])).mul
      (isTotallyNonnegRect_bilow n p b₂ (fun q _ _ ↦ (lowSlot_nonneg hB (by omega) q).1)
        (fun q _ _ ↦ (lowSlot_nonneg hB (by omega) q).2))
  have hcn_tail : tailMat.IsTotallyNonnegRect :=
    ((isTotallyNonnegRect_rangeProdDesc fun _ hk1 _ ↦ lowerFactor_isTotallyNonnegRect hB hk1).mul
      (isTotallyNonnegRect_rectDiagMatrix fun _ ↦ hB.2 _ _)).mul
      (isTotallyNonnegRect_rangeProdAsc fun _ hl1 _ ↦ upperFactor_isTotallyNonnegRect hB hl1)
  have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hcn_hi.mul hcn_mid) hcn_tail
    (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcn_hi hcn_mid
      (refl_step μ (rangeProdDesc (min n (p + 3)) n res.lowerFactor)) hP)
    (refl_step μ tailMat)
  rw [Nat.zero_add, Nat.add_zero] at hmul
  have hLHS :
      rangeProdDesc (min n (p + 3)) n res.lowerFactor *
          (bilow n p b₂ mBar mOff *
            bilow n p b₂ (lowSlotBar B (p + 1)) (lowSlotOff B (p + 1))) *
          tailMat =
        elemLow n p u₀ w * B.eval := by
    rw [← hmerge, ← hL1_in]
    calc rangeProdDesc (min n (p + 3)) n res.lowerFactor *
            (elemLow n p u₀ w * rangeProdDesc (p + 2) (min n (p + 3)) B.lowerFactor *
              B.lowerFactor (p + 1)) * tailMat
        = (rangeProdDesc (min n (p + 3)) n res.lowerFactor * elemLow n p u₀ w) *
            (rangeProdDesc (p + 2) (min n (p + 3)) B.lowerFactor * B.lowerFactor (p + 1) *
              tailMat) := by simp only [Matrix.mul_assoc]
      _ = elemLow n p u₀ w * B.eval := by
          rw [← hchi, BDRep.eval_def, hsplit B.lowerFactor]; dsimp [tailMat]
          simp only [Matrix.mul_assoc]
  have hRHS :
      rangeProdDesc (min n (p + 3)) n res.lowerFactor *
          (bilow n (p + 1) b₂ out.yBar out.y * bilow n p b₂ out.xBar out.x) *
          tailMat =
        res.eval := by
    calc rangeProdDesc (min n (p + 3)) n res.lowerFactor *
            (bilow n (p + 1) b₂ out.yBar out.y * bilow n p b₂ out.xBar out.x) * tailMat
        = rangeProdDesc (min n (p + 3)) n res.lowerFactor *
            bilow n (p + 1) b₂ out.yBar out.y * (bilow n p b₂ out.xBar out.x * tailMat) := by
          simp only [Matrix.mul_assoc]
      _ = res.eval := by
          rw [htrunc, ← hres1, ← hres2, BDRep.eval_def, hsplit res.lowerFactor,
            hres_lo, hres_D, hres_U]; dsimp [tailMat]; simp only [Matrix.mul_assoc]
  rw [hLHS, hRHS] at hmul
  refine hmul.mono ?_
  have hb₂m : b₂ - p ≤ m + 1 := by dsimp [b₂]; omega
  exact stepRelBound_mono_left (le_trans (Nat.mul_le_mul_left 14 hb₂m) (by omega)) hμ0 hμ1

/-- Exact zero-rounding identity for `leftMulUnitElemLowBDFL` requiring only nonnegativity. -/
theorem leftMulUnitElemLowBDFL_zero_eq {n m : ℕ} (p : ℕ) {u₀ w : ℝ} (hu₀ : 0 ≤ u₀) (hw : 0 ≤ w)
    {B : BDRep n m ℝ} (hB : B.IsNonneg) :
    (leftMulUnitElemLowBDFL p u₀ w B RoundEnv.zero).IsNonneg ∧
      (leftMulUnitElemLowBDFL p u₀ w B RoundEnv.zero).eval = elemLow n p u₀ w * B.eval := by
  dsimp only [leftMulUnitElemLowBDFL]; by_cases hnp : n ≤ p + 1
  · rw [ite_eq_left hnp, elemLow_eq_elemUpp_of_le hnp]
    have h := leftMulElemUppBDFL_zero_eq p hu₀ le_rfl hB
    exact ⟨h.1, h.2.1⟩
  · rw [ite_eq_right hnp]
    let b₂ := min (n - 1) (m + p + 1)
    let mBar : ℕ → ℝ := fun q ↦ if q = p then u₀ else lowSlotBar B (p + 2) q
    let mOff : ℕ → ℝ := fun q ↦ if q = p then w else lowSlotOff B (p + 2) q
    let out := passThroughLL n p mBar mOff (lowSlotBar B (p + 1)) (lowSlotOff B (p + 1))
    let res : BDRep n m ℝ :=
      { gBar := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + (p + 1) then out.xBar ((j : ℕ) + p)
          else if (i : ℕ) = (j : ℕ) + (p + 2) then out.yBar ((j : ℕ) + (p + 1)) else B.gBar i j
        g := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + (p + 1) then out.x ((j : ℕ) + p)
          else if (i : ℕ) = (j : ℕ) + (p + 2) then out.y ((j : ℕ) + (p + 1)) else B.g i j }
    simp only [passThroughLLFL_zero]
    change res.IsNonneg ∧ res.eval = elemLow n p u₀ w * B.eval
    obtain ⟨hx_nn, hx0_nn, hy_nn, hy0_nn, _⟩ := passThroughLL_nonneg_and_unit n p
      (xBar := mBar) (x := mOff) (yBar := lowSlotBar B (p + 1)) (y := lowSlotOff B (p + 1))
      (fun q _ _ ↦ by dsimp [mBar]; split_ifs; exacts [hu₀, (lowSlot_nonneg hB (by omega) q).1])
      (fun q _ _ ↦ by dsimp [mOff]; split_ifs; exacts [hw, (lowSlot_nonneg hB (by omega) q).2])
      (fun q _ _ ↦ (lowSlot_nonneg hB (by omega) q).1)
      (fun q _ _ ↦ (lowSlot_nonneg hB (by omega) q).2)
    have hres_nn : res.IsNonneg := ⟨fun i j hij ↦ by
        dsimp [res]; split_ifs; exacts [hx_nn _, hy_nn _, hB.1 i j hij],
      fun i j ↦ by dsimp [res]; split_ifs; exacts [hx0_nn _, hy0_nn _, hB.2 i j]⟩
    have hsup := passThroughLL_bilow_support n p b₂ (by dsimp [b₂]; omega) (by dsimp [b₂]; omega)
      (xBar := mBar) (x := mOff) (yBar := lowSlotBar B (p + 1)) (y := lowSlotOff B (p + 1))
      (fun q _ _ ↦ by dsimp [mBar]; split_ifs; exacts [hu₀, (lowSlot_nonneg hB (by omega) q).1])
      (fun q _ _ ↦ by dsimp [mOff]; split_ifs; exacts [hw, (lowSlot_nonneg hB (by omega) q).2])
      (fun q _ _ ↦ (lowSlot_nonneg hB (by omega) q).1)
      (fun q _ _ ↦ (lowSlot_nonneg hB (by omega) q).2)
      (fun q hqb _ ↦ by
        have hqp : q ≠ p := by dsimp [b₂] at hqb; omega
        have hnact : ¬ (q + 1 < n ∧ q + 1 - (p + 2) < m ∧ p + 2 ≤ q + 1) := by
          dsimp [b₂] at hqb; omega
        refine ⟨?_, fun _ ↦ ?_⟩
        · dsimp [mBar, lowSlotBar]; rw [ite_eq_right hqp, dite_eq_right hnact]
        · dsimp [mOff, lowSlotOff]; rw [ite_eq_right hqp, dite_eq_right hnact])
      (fun q hqb _ ↦ by
        have hnact : ¬ (q + 1 < n ∧ q + 1 - (p + 1) < m ∧ p + 1 ≤ q + 1) := by
          dsimp [b₂] at hqb; omega
        exact ⟨by dsimp [lowSlotBar]; exact dite_eq_right hnact,
          fun _ ↦ by dsimp [lowSlotOff]; exact dite_eq_right hnact⟩)
    have hpert := leftMulUnitElemLowBDFL_minor_step p hnp le_rfl zero_lt_one hu₀ hw hB out res
      hres_nn (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (hasRelMinorPerturb_of_eq le_rfl zero_lt_one hsup.symm)
    rw [stepRelBound_zero_right] at hpert
    exact ⟨hres_nn, hpert.eq_of_zero⟩

theorem leftMulUnitElemLowBDFL_spec {n m : ℕ} (p : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ w₀ w : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : u₀ = 0 ∨ u₀ = 1) (hw₀ : 0 ≤ w₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsw : PosScale w₀ w) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := leftMulUnitElemLowBDFL p u₀ w₀ B₀ RoundEnv.zero
    let res := leftMulUnitElemLowBDFL p u₀ w B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = elemLow n p u₀ w₀ * B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (60 * (m + 1)) μ) (elemLow n p u₀ w * B.eval) res.eval := by
  have hu₀_nn : 0 ≤ u₀ := zero_le_unit_low hu₀
  have hB : B.IsNonneg := hpsB.isNonneg hB₀
  have hw : 0 ≤ w := hpsw.nonneg hw₀
  obtain ⟨hres0_nn, hres0_eval⟩ := leftMulUnitElemLowBDFL_zero_eq p hu₀_nn hw₀ hB₀
  have hres0_u : (leftMulUnitElemLowBDFL p u₀ w₀ B₀ RoundEnv.zero).IsUnitNormalized :=
    leftMulUnitElemLowBDFL_isUnitNormalized p hu₀ w₀ hB₀_u RoundEnv.zero
  dsimp only [leftMulUnitElemLowBDFL]; by_cases hnp : n ≤ p + 1
  · simp only [leftMulUnitElemLowBDFL, ite_eq_left hnp] at hres0_nn hres0_u hres0_eval ⊢
    rw [elemLow_eq_elemUpp_of_le hnp, elemLow_eq_elemUpp_of_le hnp]
    exact leftMulElemUppBDFL_spec p hμ0 hμ1 hρ hu₀_nn le_rfl hB₀ hB₀_u (.refl u₀) (.refl 0) hpsB
  · simp only [leftMulUnitElemLowBDFL, ite_eq_right hnp] at hres0_nn hres0_u hres0_eval ⊢
    let b₂ := min (n - 1) (m + p + 1)
    have hb_le : p ≤ b₂ ∧ b₂ ≤ n := ⟨by omega, by omega⟩
    let mBar₀ : ℕ → ℝ := fun q ↦ if q = p then u₀ else lowSlotBar B₀ (p + 2) q
    let mOff₀ : ℕ → ℝ := fun q ↦ if q = p then w₀ else lowSlotOff B₀ (p + 2) q
    let mBar : ℕ → ℝ := fun q ↦ if q = p then u₀ else lowSlotBar B (p + 2) q
    let mOff : ℕ → ℝ := fun q ↦ if q = p then w else lowSlotOff B (p + 2) q
    have hm_u : ∀ k, 1 ≤ k → ∀ q, lowSlotBar B₀ k q = 0 ∨ lowSlotBar B₀ k q = 1 :=
      fun k _ q ↦ by dsimp [lowSlotBar]; split_ifs; exacts [hB₀_u _ _ (by dsimp; omega), Or.inr rfl]
    have hx_nn : ∀ {B' : BDRep n m ℝ}, B'.IsNonneg → ∀ k q, 0 ≤ lowSlotOff B' k q :=
      fun hB' k q ↦ by dsimp [lowSlotOff]; split_ifs; exacts [hB'.2 _ _, le_rfl]
    obtain ⟨hpsB1, hpsB2⟩ := (BDRep.posScaled_def B₀ B).mp hpsB
    have hps := passThroughLLFL_spec
      (xBar₀ := mBar₀) (x₀ := mOff₀) (yBar₀ := lowSlotBar B₀ (p + 1))
      (y₀ := lowSlotOff B₀ (p + 1)) (xBar := mBar) (x := mOff)
      (yBar := lowSlotBar B (p + 1)) (y := lowSlotOff B (p + 1))
      hb_le.1 hb_le.2 hμ0 hμ1 hρ
      (fun q ↦ by dsimp [mBar₀]; split_ifs; exacts [hu₀, hm_u (p + 2) (by omega) q])
      (hm_u (p + 1) (by omega))
      (fun q _ _ ↦ by dsimp [mOff₀]; split_ifs; exacts [hw₀, hx_nn hB₀ (p + 2) q])
      (fun q _ _ ↦ hx_nn hB₀ (p + 1) q)
      (fun q hqb _ ↦ by
        have hqp : q ≠ p := by dsimp [b₂] at hqb; omega
        have hnact : ¬ (q + 1 < n ∧ q + 1 - (p + 2) < m ∧ p + 2 ≤ q + 1) := by
          dsimp [b₂] at hqb; omega
        refine ⟨?_, fun _ ↦ ?_⟩
        · dsimp [mBar₀, lowSlotBar]; rw [ite_eq_right hqp, dite_eq_right hnact]
        · dsimp [mOff₀, lowSlotOff]; rw [ite_eq_right hqp, dite_eq_right hnact])
      (fun q hqb _ ↦ by
        have hnact : ¬ (q + 1 < n ∧ q + 1 - (p + 1) < m ∧ p + 1 ≤ q + 1) := by
          dsimp [b₂] at hqb; omega
        exact ⟨by dsimp [lowSlotBar]; exact dite_eq_right hnact,
          fun _ ↦ by dsimp [lowSlotOff]; exact dite_eq_right hnact⟩)
      (fun q _ _ ↦ by
        dsimp [mBar, mBar₀]; split_ifs
        exacts [rfl, by dsimp [lowSlotBar]; split_ifs; exacts [hpsB1 _ _, rfl]])
      (fun q _ _ ↦ by dsimp [lowSlotBar]; split_ifs; exacts [hpsB1 _ _, rfl])
      (fun q _ _ ↦ by
        dsimp [mOff, mOff₀]; split_ifs
        exacts [hpsw, by dsimp [lowSlotOff]; split_ifs; exacts [hpsB2 _ _, .refl 0]])
      (fun q _ _ ↦ by dsimp [lowSlotOff]; split_ifs; exacts [hpsB2 _ _, .refl 0])
    set out₀ := passThroughLLFL n p mBar₀ mOff₀
      (lowSlotBar B₀ (p + 1)) (lowSlotOff B₀ (p + 1)) RoundEnv.zero
    set out := passThroughLLFL n p mBar mOff
      (lowSlotBar B (p + 1)) (lowSlotOff B (p + 1)) ρ
    obtain ⟨_, _, _, _, _, _, _, hxb_eq, hyb_eq, hps_x, hps_y, hpass⟩ := hps
    let res₀ : BDRep n m ℝ :=
      { gBar := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + (p + 1) then out₀.xBar ((j : ℕ) + p)
          else if (i : ℕ) = (j : ℕ) + (p + 2) then out₀.yBar ((j : ℕ) + (p + 1)) else B₀.gBar i j
        g := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + (p + 1) then out₀.x ((j : ℕ) + p)
          else if (i : ℕ) = (j : ℕ) + (p + 2) then out₀.y ((j : ℕ) + (p + 1)) else B₀.g i j }
    let res : BDRep n m ℝ :=
      { gBar := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + (p + 1) then out.xBar ((j : ℕ) + p)
          else if (i : ℕ) = (j : ℕ) + (p + 2) then out.yBar ((j : ℕ) + (p + 1)) else B.gBar i j
        g := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + (p + 1) then out.x ((j : ℕ) + p)
          else if (i : ℕ) = (j : ℕ) + (p + 2) then out.y ((j : ℕ) + (p + 1)) else B.g i j }
    have hres_ps : BDRep.PosScaled res₀ res := (BDRep.posScaled_def res₀ res).mpr ⟨fun i j ↦ by
        dsimp [res, res₀]; split_ifs; exacts [hxb_eq _, hyb_eq _, hpsB1 i j],
      fun i j ↦ by dsimp [res, res₀]; split_ifs; exacts [hps_x _, hps_y _, hpsB2 i j]⟩
    have hres_nn : res.IsNonneg := hres_ps.isNonneg hres0_nn
    exact ⟨hres0_nn, hres0_u, hres0_eval, hres_ps, hres_nn,
      leftMulUnitElemLowBDFL_minor_step p hnp hμ0 hμ1 hu₀_nn hw hB out res hres_nn
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hpass⟩

/-- Rows strictly above `p` (`(i : ℕ) < p`) are unchanged by `leftMulUnitElemLowBDFL p u₀ w B ρ`. -/
theorem leftMulUnitElemLowBDFL_row_eq_of_lt {n m : ℕ} (p : ℕ) (u₀ w : ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) {i : Fin n} (hi : (i : ℕ) < p) (j : Fin m) :
    (leftMulUnitElemLowBDFL p u₀ w B ρ).gBar i j = B.gBar i j ∧
      (leftMulUnitElemLowBDFL p u₀ w B ρ).g i j = B.g i j := by
  dsimp [leftMulUnitElemLowBDFL]; split_ifs
  · exact leftMulElemUppBDFL_row_eq_of_lt p u₀ 0 B ρ hi j
  · exact ⟨by dsimp; split_ifs <;> first | rfl | omega,
      by dsimp; split_ifs <;> first | rfl | omega⟩

end LeftMulUnitElemLowFL

/-! ### 2. Local $O(m)$ floating-point elementary lower update `leftMulElemLowBDFL` -/

section LeftMulElemLowFL

/-- Local $O(m)$ subtraction-free floating-point left-multiplication of `B : BDRep n m ℝ` by the
elementary lower bidiagonal matrix `elemLow n p u v`. -/
def leftMulElemLowBDFL {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  if n ≤ p + 1 then leftMulElemUppBDFL p u 0 B (ρ.sub 0)
  else if u ≠ 0 then
    leftMulUnitElemLowBDFL p 1 (flDiv v u ((ρ.sub 1).pert 0))
      (leftMulElemUppBDFL p u 0 B (ρ.sub 0)) (ρ.sub 2)
  else if v ≠ 0 then
    leftMulUnitElemLowBDFL p 0 1 (leftMulElemUppBDFL p v 0 B (ρ.sub 0)) (ρ.sub 2)
  else leftMulElemUppBDFL p 0 0 B (ρ.sub 0)

theorem leftMulElemLowBDFL_isUnitNormalized {n m : ℕ} (p : ℕ) (u v : ℝ) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (leftMulElemLowBDFL p u v B ρ).IsUnitNormalized := by
  dsimp [leftMulElemLowBDFL]
  by_cases hnp : n ≤ p + 1
  · rw [ite_eq_left hnp]; exact leftMulElemUppBDFL_isUnitNormalized p u 0 hB (ρ.sub 0)
  · rw [ite_eq_right hnp]; by_cases hu0 : u ≠ 0
    · rw [ite_eq_left hu0]
      exact leftMulUnitElemLowBDFL_isUnitNormalized p (Or.inr rfl) _
        (leftMulElemUppBDFL_isUnitNormalized p u 0 hB (ρ.sub 0)) (ρ.sub 2)
    · rw [ite_eq_right hu0]; by_cases hv0 : v ≠ 0
      · rw [ite_eq_left hv0]
        exact leftMulUnitElemLowBDFL_isUnitNormalized p (Or.inl rfl) 1
          (leftMulElemUppBDFL_isUnitNormalized p v 0 hB (ρ.sub 0)) (ρ.sub 2)
      · rw [ite_eq_right hv0]; exact leftMulElemUppBDFL_isUnitNormalized p 0 0 hB (ρ.sub 0)

theorem leftMulElemLowBDFL_zero_eq {n m : ℕ} (p : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {B : BDRep n m ℝ} (hB : B.IsNonneg) :
    (leftMulElemLowBDFL p u v B RoundEnv.zero).IsNonneg ∧
      (leftMulElemLowBDFL p u v B RoundEnv.zero).eval = elemLow n p u v * B.eval ∧
      (leftMulElemLowBDFL p u v B RoundEnv.zero).eval = (leftMulElemLowBD p u v B).eval := by
  have hmain : (leftMulElemLowBDFL p u v B RoundEnv.zero).IsNonneg ∧
      (leftMulElemLowBDFL p u v B RoundEnv.zero).eval = elemLow n p u v * B.eval := by
    dsimp [leftMulElemLowBDFL]; by_cases hnp : n ≤ p + 1
    · rw [ite_eq_left hnp, RoundEnv.sub_zero, elemLow_eq_elemUpp_of_le hnp]
      have h := leftMulElemUppBDFL_zero_eq p hu le_rfl hB
      exact ⟨h.1, h.2.1⟩
    · rw [ite_eq_right hnp]; by_cases hu0 : u ≠ 0
      · rw [ite_eq_left hu0, RoundEnv.sub_zero, RoundEnv.sub_zero, RoundEnv.sub_zero,
          RoundEnv.zero_pert, flDiv_zero_pert]
        have h1 := leftMulElemUppBDFL_zero_eq p hu le_rfl hB
        have h2 := leftMulUnitElemLowBDFL_zero_eq p zero_le_one (div_nonneg hv hu) h1.1
        exact ⟨h2.1, by rw [h2.2, h1.2.1, ← Matrix.mul_assoc, elemLow_mul_elemUpp_zero,
          one_mul, div_mul_cancel₀ _ hu0]⟩
      · rw [ite_eq_right hu0]; have hue : u = 0 := not_not.mp hu0; subst hue
        by_cases hv0 : v ≠ 0
        · rw [ite_eq_left hv0, RoundEnv.sub_zero, RoundEnv.sub_zero]
          have h1 := leftMulElemUppBDFL_zero_eq p hv le_rfl hB
          have h2 := leftMulUnitElemLowBDFL_zero_eq p le_rfl zero_le_one h1.1
          exact ⟨h2.1, by rw [h2.2, h1.2.1, ← Matrix.mul_assoc, elemLow_mul_elemUpp_zero,
            zero_mul, one_mul]⟩
        · rw [ite_eq_right hv0, RoundEnv.sub_zero]; have hve : v = 0 := not_not.mp hv0; subst hve
          rw [elemLow_zero_eq_elemUpp_zero]
          have h := leftMulElemUppBDFL_zero_eq p le_rfl le_rfl hB
          exact ⟨h.1, h.2.1⟩
  exact ⟨hmain.1, hmain.2, hmain.2.trans (leftMulElemLowBD_eval p hu hv hB).symm⟩

theorem leftMulElemLowBDFL_spec {n m : ℕ} (p : ℕ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u v : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsu : PosScale u₀ u) (hpsv : PosScale v₀ v) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := leftMulElemLowBDFL p u₀ v₀ B₀ RoundEnv.zero
    let res := leftMulElemLowBDFL p u v B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = elemLow n p u₀ v₀ * B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (121 * (m + 1)) μ)
        (elemLow n p u v * B.eval) res.eval := by
  intro res₀ res
  have hB : B.IsNonneg := hpsB.isNonneg hB₀
  have hu : 0 ≤ u := hpsu.nonneg hu₀; have hv : 0 ≤ v := hpsv.nonneg hv₀
  dsimp only [res₀, res, leftMulElemLowBDFL]
  by_cases hnp : n ≤ p + 1
  · rw [ite_eq_left hnp, ite_eq_left hnp, RoundEnv.sub_zero,
      elemLow_eq_elemUpp_of_le hnp, elemLow_eq_elemUpp_of_le hnp]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := leftMulElemUppBDFL_spec p hμ0 hμ1 (hρ.sub 0)
      hu₀ le_rfl hB₀ hB₀_u hpsu (.refl 0) hpsB
    refine ⟨h1, h2, h3, h4, h5, h6.mono ?_⟩
    exact stepRelBound_mono_left (by omega) hμ0 hμ1
  · rw [ite_eq_right hnp, ite_eq_right hnp]
    by_cases hu0 : u₀ ≠ 0
    · have hu_nz : u ≠ 0 := hpsu.ne_zero_iff.mpr hu0
      rw [ite_eq_left hu0, ite_eq_left hu_nz, RoundEnv.sub_zero, RoundEnv.sub_zero,
        RoundEnv.sub_zero, RoundEnv.zero_pert, flDiv_zero_pert]
      obtain ⟨h1_nn, h1_u, h1_ev, h1_ps, _, h1_pert⟩ := leftMulElemUppBDFL_spec p hμ0 hμ1
        (hρ.sub 0) hu₀ le_rfl hB₀ hB₀_u hpsu (.refl 0) hpsB
      have hpsw : PosScale (v₀ / u₀) (flDiv v u ((ρ.sub 1).pert 0)) :=
        hpsv.flDiv hpsu ((hρ.sub 1).apply 0) hμ1
      obtain ⟨h2_nn, h2_u, h2_ev, h2_ps, h2_nn', h2_pert⟩ := leftMulUnitElemLowBDFL_spec p hμ0 hμ1
        (hρ.sub 2) (Or.inr rfl) (div_nonneg hv₀ hu₀) h1_nn h1_u hpsw h1_ps
      refine ⟨h2_nn, h2_u, ?_, h2_ps, h2_nn', ?_⟩
      · rw [h2_ev, h1_ev, ← Matrix.mul_assoc, elemLow_mul_elemUpp_zero, one_mul,
          div_mul_cancel₀ _ hu0]
      · have hw_rel : RelApprox 1 μ (v / u) (flDiv v u ((ρ.sub 1).pert 0)) := by
          rw [flDiv_def]; exact relApprox_one_round hμ0 hμ1 ((hρ.sub 1).apply 0)
        have hE : HasRelMinorPerturb (stepRelBound 1 μ)
            (elemLow n p 1 (v / u)) (elemLow n p 1 (flDiv v u ((ρ.sub 1).pert 0))) :=
          hasRelMinorPerturb_elemLow_rel n p hμ0 hμ1
            (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 1)) hw_rel
        have hmid := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
          (isTotallyNonnegRect_elemLow n p zero_le_one (div_nonneg hv hu))
          ((isTotallyNonnegRect_elemUpp n p hu le_rfl).mul (B.isTotallyNonnegRect hB))
          hE h1_pert
        rw [← Matrix.mul_assoc, elemLow_mul_elemUpp_zero, one_mul, div_mul_cancel₀ _ hu_nz] at hmid
        refine (hmid.trans_stepRelBound hμ0 hμ1 h2_pert).mono ?_
        exact stepRelBound_mono_left (by omega) hμ0 hμ1
    · have hu_z : u = 0 := not_not.mp ((mt hpsu.ne_zero_iff.mp) hu0)
      have hu₀_z : u₀ = 0 := not_not.mp hu0
      rw [ite_eq_right hu0, ite_eq_right (not_not.mpr hu_z)]
      by_cases hv0 : v₀ ≠ 0
      · have hv_nz : v ≠ 0 := hpsv.ne_zero_iff.mpr hv0
        rw [ite_eq_left hv0, ite_eq_left hv_nz, RoundEnv.sub_zero, RoundEnv.sub_zero]
        obtain ⟨h1_nn, h1_u, h1_ev, h1_ps, _, h1_pert⟩ := leftMulElemUppBDFL_spec p hμ0 hμ1
          (hρ.sub 0) hv₀ le_rfl hB₀ hB₀_u hpsv (.refl 0) hpsB
        obtain ⟨h2_nn, h2_u, h2_ev, h2_ps, h2_nn', h2_pert⟩ := leftMulUnitElemLowBDFL_spec p hμ0 hμ1
          (hρ.sub 2) (Or.inl rfl) zero_le_one h1_nn h1_u (.refl 1) h1_ps
        refine ⟨h2_nn, h2_u, ?_, h2_ps, h2_nn', ?_⟩
        · rw [h2_ev, h1_ev, ← Matrix.mul_assoc, elemLow_mul_elemUpp_zero, zero_mul, one_mul,
            hu₀_z]
        · have hmid := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
            (isTotallyNonnegRect_elemLow n p le_rfl zero_le_one)
            ((isTotallyNonnegRect_elemUpp n p hv le_rfl).mul (B.isTotallyNonnegRect hB))
            (refl_step μ (elemLow n p 0 1)) h1_pert
          have hzero_mul :
              elemLow n p (0 : ℝ) 1 * (elemUpp n p v 0 * B.eval) = elemLow n p u v * B.eval := by
            rw [← Matrix.mul_assoc, elemLow_mul_elemUpp_zero, zero_mul, one_mul, ← hu_z]
          rw [Nat.zero_add, hzero_mul] at hmid
          refine (hmid.trans_stepRelBound hμ0 hμ1 h2_pert).mono ?_
          exact stepRelBound_mono_left (by omega) hμ0 hμ1
      · have hv_z : v = 0 := not_not.mp ((mt hpsv.ne_zero_iff.mp) hv0)
        have hv₀_z : v₀ = 0 := not_not.mp hv0
        rw [ite_eq_right hv0, ite_eq_right (not_not.mpr hv_z), RoundEnv.sub_zero]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := leftMulElemUppBDFL_spec p hμ0 hμ1 (hρ.sub 0)
          le_rfl le_rfl hB₀ hB₀_u (.refl 0) (.refl 0) hpsB
        rw [hu₀_z, hv₀_z, elemLow_zero_eq_elemUpp_zero]
        rw [hu_z, hv_z, elemLow_zero_eq_elemUpp_zero]
        refine ⟨h1, h2, h3, h4, h5, h6.mono ?_⟩
        exact stepRelBound_mono_left (by omega) hμ0 hμ1

theorem leftMulElemLowBDFL_mul_pert {n m : ℕ} (p : ℕ) {ku kv kB : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u v : ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsu : PosScale u₀ u) (hpsv : PosScale v₀ v) (hpsB : BDRep.PosScaled B₀ B)
    (hru : RelApprox ku μ u₀ u) (hrv : RelApprox kv μ v₀ v)
    (hrB : HasRelMinorPerturb (stepRelBound kB μ) B₀.eval B.eval) :
    HasRelMinorPerturb (stepRelBound (ku + kv + kB + 121 * (m + 1)) μ)
      (elemLow n p u₀ v₀ * B₀.eval) (leftMulElemLowBDFL p u v B ρ).eval := by
  have hE : HasRelMinorPerturb (stepRelBound (ku + kv) μ) (elemLow n p u₀ v₀) (elemLow n p u v) :=
    hasRelMinorPerturb_elemLow_rel n p hμ0 hμ1
      (relApprox_mono (by omega) hμ0 hμ1 hru) (relApprox_mono (by omega) hμ0 hμ1 hrv)
  have h_in := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (isTotallyNonnegRect_elemLow n p hu₀ hv₀) (B₀.isTotallyNonnegRect hB₀) hE hrB
  obtain ⟨_, _, _, _, _, h_out⟩ :=
    leftMulElemLowBDFL_spec p hμ0 hμ1 hρ hu₀ hv₀ hB₀ hB₀_u hpsu hpsv hpsB
  exact h_in.trans_stepRelBound hμ0 hμ1 h_out

/-- Rows strictly above `p` (`(i : ℕ) < p`) are unchanged by `leftMulElemLowBDFL p u v B ρ`. -/
theorem leftMulElemLowBDFL_row_eq_of_lt {n m : ℕ} (p : ℕ) (u v : ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) {i : Fin n} (hi : (i : ℕ) < p) (j : Fin m) :
    (leftMulElemLowBDFL p u v B ρ).gBar i j = B.gBar i j ∧
      (leftMulElemLowBDFL p u v B ρ).g i j = B.g i j := by
  dsimp [leftMulElemLowBDFL]
  by_cases hnp : n ≤ p + 1
  · rw [ite_eq_left hnp]; exact leftMulElemUppBDFL_row_eq_of_lt p u 0 B (ρ.sub 0) hi j
  · rw [ite_eq_right hnp]; by_cases hu0 : u ≠ 0
    · rw [ite_eq_left hu0]
      obtain ⟨h1, h2⟩ := leftMulUnitElemLowBDFL_row_eq_of_lt p 1 _ _ (ρ.sub 2) hi j
      obtain ⟨h3, h4⟩ := leftMulElemUppBDFL_row_eq_of_lt p u 0 B (ρ.sub 0) hi j
      exact ⟨h1.trans h3, h2.trans h4⟩
    · rw [ite_eq_right hu0]; by_cases hv0 : v ≠ 0
      · rw [ite_eq_left hv0]
        obtain ⟨h1, h2⟩ := leftMulUnitElemLowBDFL_row_eq_of_lt p 0 1 _ (ρ.sub 2) hi j
        obtain ⟨h3, h4⟩ := leftMulElemUppBDFL_row_eq_of_lt p v 0 B (ρ.sub 0) hi j
        exact ⟨h1.trans h3, h2.trans h4⟩
      · rw [ite_eq_right hv0]; exact leftMulElemUppBDFL_row_eq_of_lt p 0 0 B (ρ.sub 0) hi j

end LeftMulElemLowFL

end
end Papers.arxiv_2510_10502
