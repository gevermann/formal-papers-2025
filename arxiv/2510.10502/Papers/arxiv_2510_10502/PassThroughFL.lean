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

public import Papers.arxiv_2510_10502.RoundingModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floating-Point Subtraction-Free Lower Pass-Through and Row Resizing

This module formalizes exact zero/bar pattern invariance (`BDRep.SameSign`, `BDRep.PosScaled`),
floating-point `BDRep` last-row scaling and downdating (`BDRep.scaleLastRowFL`,
`BDRep.takeRowsFL`, `BDRep.resizeRowsFL`), and the subtraction-free lower-factor pass-through sweep
(`stepElemUpp2LowerFL`, `sweepLowerStepsFL`) for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.BDRep.SameSign`, `Papers.arxiv_2510_10502.BDRep.PosScaled`:
  exact `gBar` and zero/sign-pattern preservation invariants across floating-point `BDRep` updates.
* `Papers.arxiv_2510_10502.BDRep.scaleLastRowFL`,
  `Papers.arxiv_2510_10502.BDRep.takeRowsFL`,
  `Papers.arxiv_2510_10502.BDRep.resizeRowsFL`: floating-point `BDRep` row scaling and resizing.
* `Papers.arxiv_2510_10502.stepElemUpp2LowerFL`,
  `Papers.arxiv_2510_10502.sweepLowerStepsFL`: floating-point subtraction-free lower pass-through
  steps with exact unit-normalization, positive scaling, and $O(\mu)$ compound-minor bounds.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 2.1,
  Section 3, and Section 4.3 (line 853).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset
open FloatingPoint (flAdd flMul flAdd_def flMul_def)

noncomputable section

/-! ### 1. Exact zero/bar invariants (`BDRep.SameSign`) and positive scaling (`BDRep.PosScaled`) -/

section SameSignAndResizeFL

/-- Exact agreement of `gBar` entries and exact zero-pattern equivalence of `g` entries between an
exact `BDRep` and a computed `BDRep`. -/
def BDRep.SameSign {n m : ℕ} (B BHat : BDRep n m ℝ) : Prop :=
  (∀ i j, BHat.gBar i j = B.gBar i j) ∧ (∀ i j, BHat.g i j = 0 ↔ B.g i j = 0)

/-- Definitional expansion of `BDRep.SameSign`. -/
theorem BDRep.sameSign_def {n m : ℕ} (B BHat : BDRep n m ℝ) :
    BDRep.SameSign B BHat =
      ((∀ i j, BHat.gBar i j = B.gBar i j) ∧ (∀ i j, BHat.g i j = 0 ↔ B.g i j = 0)) := by rfl

theorem BDRep.SameSign.refl {n m : ℕ} (B : BDRep n m ℝ) : BDRep.SameSign B B :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

theorem BDRep.SameSign.symm {n m : ℕ} {B₁ B₂ : BDRep n m ℝ} (h : BDRep.SameSign B₁ B₂) :
    BDRep.SameSign B₂ B₁ := ⟨fun i j ↦ (h.1 i j).symm, fun i j ↦ (h.2 i j).symm⟩

theorem BDRep.SameSign.trans {n m : ℕ} {B₁ B₂ B₃ : BDRep n m ℝ}
    (h₁ : BDRep.SameSign B₁ B₂) (h₂ : BDRep.SameSign B₂ B₃) : BDRep.SameSign B₁ B₃ :=
  ⟨fun i j ↦ (h₂.1 i j).trans (h₁.1 i j), fun i j ↦ (h₂.2 i j).trans (h₁.2 i j)⟩

theorem BDRep.SameSign.transpose {n m : ℕ} {B BHat : BDRep n m ℝ} (h : BDRep.SameSign B BHat) :
    BDRep.SameSign B.transpose BHat.transpose := ⟨fun i j ↦ h.1 j i, fun i j ↦ h.2 j i⟩

theorem BDRep.SameSign.castDim {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    {B BHat : BDRep n m ℝ} (h : BDRep.SameSign B BHat) :
    BDRep.SameSign (B.castDim hn hm) (BHat.castDim hn hm) := by subst hn; subst hm; exact h

theorem BDRep.SameSign.isUnitNormalized {n m : ℕ} {B BHat : BDRep n m ℝ}
    (h : BDRep.SameSign B BHat) (hu : B.IsUnitNormalized) : BHat.IsUnitNormalized :=
  fun i j hij ↦ h.1 i j ▸ hu i j hij

/-- Positive entrywise `g`-scaling relation with identical `gBar` entries on `BDRep n m ℝ`. -/
def BDRep.PosScaled {n m : ℕ} (B₀ B : BDRep n m ℝ) : Prop :=
  (∀ i j, B.gBar i j = B₀.gBar i j) ∧ (∀ i j, PosScale (B₀.g i j) (B.g i j))

/-- Definitional expansion of `BDRep.PosScaled`. -/
theorem BDRep.posScaled_def {n m : ℕ} (B₀ B : BDRep n m ℝ) :
    BDRep.PosScaled B₀ B ↔
      ((∀ i j, B.gBar i j = B₀.gBar i j) ∧ (∀ i j, PosScale (B₀.g i j) (B.g i j))) := Iff.rfl

lemma BDRep.PosScaled.refl {n m : ℕ} (B : BDRep n m ℝ) : BDRep.PosScaled B B :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ .refl _⟩

lemma BDRep.PosScaled.trans {n m : ℕ} {B₁ B₂ B₃ : BDRep n m ℝ}
    (h₁ : BDRep.PosScaled B₁ B₂) (h₂ : BDRep.PosScaled B₂ B₃) : BDRep.PosScaled B₁ B₃ :=
  ⟨fun i j ↦ (h₂.1 i j).trans (h₁.1 i j), fun i j ↦ (h₁.2 i j).trans (h₂.2 i j)⟩

lemma BDRep.PosScaled.sameSign {n m : ℕ} {B₀ B : BDRep n m ℝ} (h : BDRep.PosScaled B₀ B) :
    BDRep.SameSign B₀ B := ⟨h.1, fun i j ↦ (h.2 i j).eq_zero_iff⟩

lemma BDRep.PosScaled.isNonneg {n m : ℕ} {B₀ B : BDRep n m ℝ}
    (h₀ : B₀.IsNonneg) (h : BDRep.PosScaled B₀ B) : B.IsNonneg :=
  ⟨fun i j hij ↦ h.1 i j ▸ h₀.1 i j hij, fun i j ↦ (h.2 i j).nonneg (h₀.2 i j)⟩

lemma BDRep.PosScaled.transpose {n m : ℕ} {B₀ B : BDRep n m ℝ} (h : BDRep.PosScaled B₀ B) :
    BDRep.PosScaled B₀.transpose B.transpose := ⟨fun i j ↦ h.1 j i, fun i j ↦ h.2 j i⟩

lemma BDRep.PosScaled.castDim {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    {B₀ B : BDRep n m ℝ} (h : BDRep.PosScaled B₀ B) :
    BDRep.PosScaled (B₀.castDim hn hm) (B.castDim hn hm) := by subst hn; subst hm; exact h

/-- Lower `k`-th bidiagonal bar slot sequence of `B`. -/
def lowerSlotBar {n m : ℕ} (B : BDRep n m ℝ) (k q : ℕ) : ℝ :=
  if hq : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1 then B.gBar ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ else 1

/-- Lower `k`-th bidiagonal off-diagonal slot sequence of `B`. -/
def lowerSlotOff {n m : ℕ} (B : BDRep n m ℝ) (k q : ℕ) : ℝ :=
  if hq : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1 then B.g ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ else 0

/-- Upper `l`-th bidiagonal bar slot sequence of `B`. -/
def upperSlotBar {n m : ℕ} (B : BDRep n m ℝ) (l q : ℕ) : ℝ :=
  if hq : q + 1 - l < n ∧ q + 1 < m ∧ l ≤ q + 1 then B.gBar ⟨q + 1 - l, hq.1⟩ ⟨q + 1, hq.2.1⟩ else 1

/-- Upper `l`-th bidiagonal off-diagonal slot sequence of `B`. -/
def upperSlotOff {n m : ℕ} (B : BDRep n m ℝ) (l q : ℕ) : ℝ :=
  if hq : q + 1 - l < n ∧ q + 1 < m ∧ l ≤ q + 1 then B.g ⟨q + 1 - l, hq.1⟩ ⟨q + 1, hq.2.1⟩ else 0

lemma lowerFactor_eq_slots {n m : ℕ} (B : BDRep n m ℝ) {k : ℕ} (hk1 : 1 ≤ k) :
    B.lowerFactor k = bilow n 0 n (lowerSlotBar B k) (lowerSlotOff B k) :=
  B.lowerFactor_eq_bilow_zero hk1

lemma upperFactor_eq_slots {n m : ℕ} (B : BDRep n m ℝ) {l : ℕ} (hl1 : 1 ≤ l) :
    B.upperFactor l = biupp m 0 m (upperSlotBar B l) (upperSlotOff B l) :=
  B.upperFactor_eq_biupp_zero hl1

lemma lowerSlot_nonneg {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsNonneg) {k : ℕ} (hk : 1 ≤ k)
    (q : ℕ) : 0 ≤ lowerSlotBar B k q ∧ 0 ≤ lowerSlotOff B k q :=
  ⟨by
    dsimp [lowerSlotBar]; split_ifs with hq
    exacts [hB.1 ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ (by
      change (q + 1 : ℕ) ≠ q + 1 - k; have := hq.2.2; exact fun h ↦ by omega), zero_le_one],
   by dsimp [lowerSlotOff]; split_ifs with hq; exacts [hB.2 _ _, le_rfl]⟩

lemma upperSlot_nonneg {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsNonneg) {l : ℕ} (hl : 1 ≤ l)
    (q : ℕ) : 0 ≤ upperSlotBar B l q ∧ 0 ≤ upperSlotOff B l q :=
  ⟨by
    dsimp [upperSlotBar]; split_ifs with hq
    exacts [hB.1 ⟨q + 1 - l, hq.1⟩ ⟨q + 1, hq.2.1⟩ (by
      change (q + 1 - l : ℕ) ≠ q + 1; have := hq.2.2; exact fun h ↦ by omega), zero_le_one],
   by dsimp [upperSlotOff]; split_ifs with hq; exacts [hB.2 _ _, le_rfl]⟩

lemma lowerFactor_isTotallyNonnegRect {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsNonneg)
    {k : ℕ} (hk1 : 1 ≤ k) : (B.lowerFactor k).IsTotallyNonnegRect := by
  rw [lowerFactor_eq_slots B hk1]
  exact isTotallyNonnegRect_bilow n 0 n (fun q _ _ ↦ (lowerSlot_nonneg hB hk1 q).1)
    (fun q _ _ ↦ (lowerSlot_nonneg hB hk1 q).2)

lemma upperFactor_isTotallyNonnegRect {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsNonneg)
    {l : ℕ} (hl1 : 1 ≤ l) : (B.upperFactor l).IsTotallyNonnegRect := by
  rw [upperFactor_eq_slots B hl1]
  exact isTotallyNonnegRect_biupp m 0 m (fun q _ _ ↦ (upperSlot_nonneg hB hl1 q).1)
    (fun q _ _ ↦ (upperSlot_nonneg hB hl1 q).2)

/-- Floating-point last-row scaling on `BDRep n m ℝ`. -/
def BDRep.scaleLastRowFL {n m : ℕ} (B : BDRep n m ℝ) (c : ℝ) (ρ : RoundEnv) : BDRep n m ℝ where
  gBar := B.gBar
  g := of fun (i : Fin n) (j : Fin m) ↦
    if (i : ℕ) + 1 = n ∧ (j : ℕ) < n then flMul c (B.g i j) (ρ.pert j) else B.g i j

@[simp] theorem BDRep.scaleLastRowFL_gBar {n m : ℕ} (B : BDRep n m ℝ) (c : ℝ) (ρ : RoundEnv) :
    (B.scaleLastRowFL c ρ).gBar = B.gBar := by rfl

@[simp] theorem BDRep.scaleLastRowFL_g_apply {n m : ℕ} (B : BDRep n m ℝ) (c : ℝ) (ρ : RoundEnv)
    (i : Fin n) (j : Fin m) : (B.scaleLastRowFL c ρ).g i j =
      if (i : ℕ) + 1 = n ∧ (j : ℕ) < n then flMul c (B.g i j) (ρ.pert j) else B.g i j := by rfl

@[simp] theorem BDRep.scaleLastRowFL_zero {n m : ℕ} (B : BDRep n m ℝ) (c : ℝ) :
    B.scaleLastRowFL c RoundEnv.zero = B.scaleLastRow c := by ext i j <;> simp

private lemma scaleLastRowFL_one_minor {n m : ℕ} {B : BDRep n m ℝ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (hB : B.IsNonneg) :
    HasRelMinorPerturb (stepRelBound m μ) B.eval (B.scaleLastRowFL 1 ρ).eval := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
  · exact hasRelMinorPerturb_of_eq hμ0 hμ1 (by ext i j; exact Fin.elim0 j)
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
  · exact hasRelMinorPerturb_of_eq hμ0 hμ1 (by ext i; exact Fin.elim0 i)
  set B1 := B.scaleLastRowFL 1 ρ
  have hU : rangeProdAsc 1 m B1.upperFactor = rangeProdAsc 1 m B.upperFactor := by
    refine rangeProdAsc_congr fun l hl1 _ ↦ ?_
    rw [upperFactor_eq_slots B1 hl1, upperFactor_eq_slots B hl1]
    refine biupp_congr_active (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
    dsimp [upperSlotOff]; split_ifs with hp <;> try rfl
    rw [BDRep.scaleLastRowFL_g_apply, ite_eq_right (by dsimp; omega)]
  let w : ℕ → ℕ := fun k ↦ if n - 1 - k < m then 1 else 0
  have hLf : ∀ k, 1 ≤ k → k < n →
      HasRelMinorPerturb (stepRelBound (w k) μ) (B.lowerFactor k) (B1.lowerFactor k) := by
    intro k hk1 hkn; by_cases hkm : n - 1 - k < m
    · rw [show w k = 1 from ite_eq_left hkm, lowerFactor_eq_slots B hk1,
        lowerFactor_eq_slots B1 hk1]
      have hwin := hasRelMinorPerturb_bilow_window n (n - 2) (n - 1) (by omega) (by omega)
        hμ0 hμ1 (lowerSlotBar B k) (lowerSlotOff B k) (lowerSlotBar B k) (lowerSlotOff B1 k)
        (fun q _ ↦ (lowerSlot_nonneg hB hk1 q).1) (fun q _ ↦ (lowerSlot_nonneg hB hk1 q).2)
        (fun _ _ _ ↦ rfl)
        (fun p _ hout ↦ by
          dsimp [lowerSlotOff]; split_ifs with hp <;> try rfl
          rw [BDRep.scaleLastRowFL_g_apply, ite_eq_right (by dsimp; omega)])
        (fun _ _ _ ↦ relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ _))
        (fun p hp1 hp2 ↦ by
          have hpeq : p = n - 2 := by omega
          subst hpeq; dsimp [lowerSlotOff]; split_ifs with hp
          · rw [BDRep.scaleLastRowFL_g_apply, ite_eq_left ⟨by dsimp; omega, by dsimp; omega⟩,
              flMul_def, one_mul]; exact relApprox_one_round hμ0 hμ1 (hρ.apply _)
          · exact relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 0))
      rwa [show 1 * (n - 1 - (n - 2)) = 1 by omega] at hwin
    · rw [show w k = 0 from ite_eq_right hkm]; refine hasRelMinorPerturb_of_eq hμ0 hμ1 ?_
      rw [lowerFactor_eq_slots B1 hk1, lowerFactor_eq_slots B hk1]
      refine bilow_congr_active (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
      dsimp [lowerSlotOff]; split_ifs with hp <;> try rfl
      rw [BDRep.scaleLastRowFL_g_apply, ite_eq_right (by dsimp; omega)]
  have hLP := hasRelMinorPerturb_rangeProdDesc_sum hμ0 hμ1 w
    (fun _ hk1 _ ↦ lowerFactor_isTotallyNonnegRect hB hk1) hLf
  have hcnLP : (rangeProdDesc 1 n B.lowerFactor).IsTotallyNonnegRect :=
    isTotallyNonnegRect_rangeProdDesc fun _ hk1 _ ↦ lowerFactor_isTotallyNonnegRect hB hk1
  have hcnD : B.diagFactor.IsTotallyNonnegRect :=
    isTotallyNonnegRect_rectDiagMatrix fun _ ↦ hB.2 _ _
  have hcnU : (rangeProdAsc 1 m B.upperFactor).IsTotallyNonnegRect :=
    isTotallyNonnegRect_rangeProdAsc fun _ hl1 _ ↦ upperFactor_isTotallyNonnegRect hB hl1
  have hsum_card : ∑ k ∈ Finset.Ico 1 n, w k ≤ n - max 1 (n - m) := by
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico (le_max_left 1 (n - m)) le_rfl)
      fun k hk1 hk2 ↦ by rw [Finset.mem_Ico] at hk1 hk2; exact ite_eq_right (by omega)]
    calc ∑ k ∈ Finset.Ico (max 1 (n - m)) n, w k
        ≤ (Finset.Ico (max 1 (n - m)) n).card • 1 :=
          Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ by dsimp [w]; split_ifs <;> omega
      _ = n - max 1 (n - m) := by simp
  generalize ∑ k ∈ Finset.Ico 1 n, w k = S at hLP hsum_card
  rw [BDRep.eval_def, BDRep.eval_def, hU]
  by_cases hnm : n ≤ m
  · have hD_eq : B1.diagFactor = elemUpp n (n - 1) (1 + ρ.pert (n - 1)) 0 * B.diagFactor := by
      rw [elemUpp_eq_lastDiag_of_succ_eq (Nat.sub_add_cancel hn0)]
      ext i j; rw [lastDiag_mul_apply, BDRep.diagFactor_def, BDRep.diagFactor_def,
        Matrix.rectDiagMatrix_apply, Matrix.rectDiagMatrix_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [dite_eq_left hij, dite_eq_left hij, BDRep.scaleLastRowFL_g_apply]
        by_cases hi : (i : ℕ) + 1 = n
        · rw [ite_eq_left hi, ite_eq_left ⟨by dsimp; omega, by dsimp; omega⟩, flMul_def, one_mul,
            show ρ.pert (i : ℕ) = ρ.pert (n - 1) from congrArg ρ.pert (by omega), mul_comm]
        · rw [ite_eq_right hi, ite_eq_right (fun h ↦ hi h.1)]
      · rw [dite_eq_right hij, dite_eq_right hij]; split_ifs <;> simp
    have hD_pert : HasRelMinorPerturb (stepRelBound 1 μ) B.diagFactor B1.diagFactor := by
      rw [hD_eq]
      have h1 : RelApprox 1 μ (1 : ℝ) (1 + ρ.pert (n - 1)) := by
        simpa using relApprox_one_round (x := (1 : ℝ)) hμ0 hμ1 (hρ.apply (n - 1))
      have hm := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
        (isTotallyNonnegRect_elemUpp n (n - 1) zero_le_one le_rfl) hcnD
        (hasRelMinorPerturb_elemUpp_rel n (n - 1) hμ0 hμ1 h1
          (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ 0)))
        (refl_step μ B.diagFactor)
      rwa [elemUpp_one_of_succ_eq (Nat.sub_add_cancel hn0) (0 : ℝ), Matrix.one_mul,
        Nat.add_zero] at hm
    exact (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hcnLP.mul hcnD) hcnU
      (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcnLP hcnD hLP hD_pert)
      (refl_step μ (rangeProdAsc 1 m B.upperFactor))).mono
        (stepRelBound_mono_left (by omega) hμ0 hμ1)
  · have hD_eq : B1.diagFactor = B.diagFactor := by
      ext i j; rw [BDRep.diagFactor_def, BDRep.diagFactor_def,
        Matrix.rectDiagMatrix_apply, Matrix.rectDiagMatrix_apply]
      split_ifs with hij <;> try rfl
      rw [BDRep.scaleLastRowFL_g_apply, ite_eq_right (by have := j.2; dsimp; omega)]
    rw [hD_eq]
    exact (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hcnLP.mul hcnD) hcnU
      (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hcnLP hcnD hLP (refl_step μ B.diagFactor))
      (refl_step μ (rangeProdAsc 1 m B.upperFactor))).mono
        (stepRelBound_mono_left (by omega) hμ0 hμ1)

lemma scaleLastRowFL_spec {n m : ℕ} {B₀ B : BDRep n m ℝ} {c₀ c cHat μ : ℝ} {ρ : RoundEnv}
    {k₀ : ℕ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (hc : 0 ≤ c) (hc_rel : RelApprox k₀ μ c cHat) (hc_ps : PosScale c₀ cHat)
    (hB : B.IsNonneg) (hps : BDRep.PosScaled B₀ B) :
    BDRep.PosScaled (B₀.scaleLastRow c₀) (B.scaleLastRowFL cHat ρ) ∧
      HasRelMinorPerturb (stepRelBound (k₀ + m) μ)
        (lastDiag n c * B.eval) (B.scaleLastRowFL cHat ρ).eval := by
  refine ⟨⟨fun i j ↦ hps.1 i j, fun i j ↦ ?_⟩, ?_⟩
  · rw [BDRep.scaleLastRowFL_g_apply, BDRep.scaleLastRow_g_apply]
    exact PosScale.ite Iff.rfl (hc_ps.flMul (hps.2 i j) (hρ.apply j) hμ1) (hps.2 i j)
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
    · exact hasRelMinorPerturb_of_eq hμ0 hμ1 (by ext i; exact Fin.elim0 i)
    have hfact : B.scaleLastRowFL cHat ρ = (B.scaleLastRowFL 1 ρ).scaleLastRow cHat := by
      ext i j; · rfl
      rw [BDRep.scaleLastRowFL_g_apply, BDRep.scaleLastRow_g_apply, BDRep.scaleLastRowFL_g_apply]
      split_ifs <;> simp [flMul_def, mul_assoc]
    rw [hfact, BDRep.scaleLastRow_eval, ← elemUpp_eq_lastDiag_of_succ_eq (Nat.sub_add_cancel hn0),
      ← elemUpp_eq_lastDiag_of_succ_eq (Nat.sub_add_cancel hn0)]
    exact HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
      (isTotallyNonnegRect_elemUpp n (n - 1) hc le_rfl) (B.isTotallyNonnegRect hB)
      (hasRelMinorPerturb_elemUpp_rel n (n - 1) hμ0 hμ1 hc_rel
        (relApprox_mono (Nat.zero_le k₀) hμ0 hμ1 (relApprox_refl μ 0)))
      (scaleLastRowFL_one_minor hμ0 hμ1 hρ hB)

private def flProdUnit : ∀ (k : ℕ), ℝ → (Fin k → ℝ) → RoundEnv → ℝ
  | 0, acc, _, _ => acc
  | k + 1, acc, f, ρ =>
    flMulUnit (flProdUnit k acc (Fin.init f) (ρ.sub 0)) (f (Fin.last k)) (ρ.pert 1)

private lemma flProdUnit_of_unit : ∀ {k : ℕ} (acc : ℝ) (f : Fin k → ℝ) (ρ : RoundEnv),
    (∀ r : Fin k, f r = 0 ∨ f r = 1) → flProdUnit k acc f ρ = acc * ∏ r : Fin k, f r
  | 0, acc, _, _, _ => by simp [flProdUnit]
  | k + 1, acc, f, ρ, hf => by
    rw [flProdUnit, Fin.prod_univ_castSucc,
      flProdUnit_of_unit acc (Fin.init f) (ρ.sub 0) (fun r ↦ hf r.castSucc)]
    have hinit : (∏ i : Fin k, Fin.init f i) = ∏ i : Fin k, f i.castSucc := rfl
    rcases hf (Fin.last k) with h | h <;> simp [hinit, h]

/-- Floating-point row downdating `takeRowsFL`, multiplying row `t - 1` by running `flMulUnit`
products of `B.gBar` at row `t`. -/
def BDRep.takeRowsFL {n m : ℕ} (B : BDRep n m ℝ) (t : ℕ) (htn : t ≤ n) (ρ : RoundEnv) :
    BDRep t m ℝ where
  gBar := of fun (i : Fin t) (j : Fin m) ↦ B.gBar ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j
  g := of fun (i : Fin t) (j : Fin m) ↦
    if hlt : t < n ∧ (i : ℕ) + 1 = t ∧ (j : ℕ) < t then
      flProdUnit ((j : ℕ) + 1) (B.g ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j)
        (fun r ↦ B.gBar ⟨t, hlt.1⟩ ⟨r, Nat.lt_of_lt_of_le r.2 j.2⟩) (ρ.sub j)
    else B.g ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j

/-- On any unit-normalized `BDRep`, `takeRowsFL` coincides identically with exact `takeRows`. -/
theorem BDRep.takeRowsFL_eq_takeRows {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsUnitNormalized)
    (t : ℕ) (htn : t ≤ n) (ρ : RoundEnv) : B.takeRowsFL t htn ρ = B.takeRows t htn := by
  ext i j; · rfl
  change (if hlt : t < n ∧ (i : ℕ) + 1 = t ∧ (j : ℕ) < t then _ else _) = _
  rw [BDRep.takeRows_g_apply]; split_ifs with hlt
  · exact flProdUnit_of_unit _ _ _ fun r ↦ hB _ _ (by have := r.2; have := hlt.2.2; dsimp; omega)
  · rfl

/-- Floating-point row resizing dispatching to `takeRowsFL` (`t ≤ n`) or `appendRows` (`n < t`). -/
def BDRep.resizeRowsFL {n m : ℕ} (B : BDRep n m ℝ) (t : ℕ) (ρ : RoundEnv) : BDRep t m ℝ :=
  if htn : t ≤ n then B.takeRowsFL t htn ρ else B.appendRows t (Nat.le_of_not_ge htn)

/-- On any unit-normalized `BDRep`, `resizeRowsFL` coincides identically with `resizeRows`. -/
theorem BDRep.resizeRowsFL_eq_resizeRows {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsUnitNormalized)
    (t : ℕ) (ρ : RoundEnv) : B.resizeRowsFL t ρ = B.resizeRows t := by
  dsimp [BDRep.resizeRowsFL]; by_cases htn : t ≤ n
  · rw [dite_eq_left htn, B.resizeRows_of_le htn]; exact B.takeRowsFL_eq_takeRows hB t htn ρ
  · rw [dite_eq_right htn, B.resizeRows_of_ge (Nat.le_of_not_ge htn)]

lemma takeRows_posScaled {n m : ℕ} {B₀ B : BDRep n m ℝ} (t : ℕ) (htn : t ≤ n)
    (hps : BDRep.PosScaled B₀ B) : BDRep.PosScaled (B₀.takeRows t htn) (B.takeRows t htn) := by
  refine ⟨fun i j ↦ hps.1 _ j, fun i j ↦ ?_⟩
  rw [BDRep.takeRows_g_apply, BDRep.takeRows_g_apply]; split_ifs with hlt
  · have hprod : (∏ r : Fin ((j : ℕ) + 1), B.gBar ⟨t, hlt.1⟩ ⟨r, Nat.lt_of_lt_of_le r.2 j.2⟩) =
        ∏ r : Fin ((j : ℕ) + 1), B₀.gBar ⟨t, hlt.1⟩ ⟨r, Nat.lt_of_lt_of_le r.2 j.2⟩ :=
      Finset.prod_congr rfl fun _ _ ↦ hps.1 _ _
    rw [hprod]; exact (hps.2 _ j).mul (.refl _)
  · exact hps.2 _ j

lemma resizeRows_posScaled {n m : ℕ} {B₀ B : BDRep n m ℝ} (t : ℕ)
    (hps : BDRep.PosScaled B₀ B) : BDRep.PosScaled (B₀.resizeRows t) (B.resizeRows t) := by
  by_cases htn : t ≤ n
  · rw [B₀.resizeRows_of_le htn, B.resizeRows_of_le htn]; exact takeRows_posScaled t htn hps
  · have hnt : n ≤ t := Nat.le_of_not_ge htn
    rw [B₀.resizeRows_of_ge hnt, B.resizeRows_of_ge hnt]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [BDRep.appendRows_gBar_apply, BDRep.appendRows_gBar_apply]
      split_ifs; exacts [hps.1 _ j, rfl]
    · rw [BDRep.appendRows_g_apply, BDRep.appendRows_g_apply]
      split_ifs; exacts [hps.2 _ j, .refl 0]

end SameSignAndResizeFL

/-! ### 2. Floating-point elementary and range-indexed `BDRep` updates -/

section ElemUpdatesFL

lemma isTotallyNonnegRect_elemUpp2 (n p : ℕ) {u₀ v₀ u₁ : ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hu₁ : 0 ≤ u₁) :
    (elemUpp2 n p u₀ v₀ u₁).IsTotallyNonnegRect := by
  rw [elemUpp2_def]
  exact isTotallyNonnegRect_biupp n p (p + 2)
    (fun _ _ _ ↦ by split_ifs; exacts [hu₀, hu₁])
    (fun _ _ _ ↦ by split_ifs; exacts [hv₀, le_rfl])

lemma lowerFactor_congr_band {n m : ℕ} {B₁ B₂ : BDRep n m ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hbar : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) + k → B₁.gBar i j = B₂.gBar i j)
    (hg : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) + k → B₁.g i j = B₂.g i j) :
    B₁.lowerFactor k = B₂.lowerFactor k := by
  rw [lowerFactor_eq_slots B₁ hk, lowerFactor_eq_slots B₂ hk]
  refine bilow_congr_active (fun q hq ↦ ?_) (fun q _ ↦ ?_)
  · rw [ite_eq_left ⟨Nat.zero_le _, hq⟩, ite_eq_left ⟨Nat.zero_le _, hq⟩]
    dsimp [lowerSlotBar]; split_ifs with hp <;> [exact hbar _ _ (by dsimp; omega); rfl]
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    dsimp [lowerSlotOff]; split_ifs with hp <;> [exact hg _ _ (by dsimp; omega); rfl]

lemma diagFactor_congr_band {n m : ℕ} {B₁ B₂ : BDRep n m ℝ}
    (hg : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) → B₁.g i j = B₂.g i j) :
    B₁.diagFactor = B₂.diagFactor := by
  ext i j; rw [BDRep.diagFactor_def, BDRep.diagFactor_def,
    Matrix.rectDiagMatrix_apply, Matrix.rectDiagMatrix_apply]
  split_ifs with hij <;> [exact hg _ _ rfl; rfl]

lemma upperFactor_congr_band {n m : ℕ} {B₁ B₂ : BDRep n m ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hbar : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = (i : ℕ) + l → B₁.gBar i j = B₂.gBar i j)
    (hg : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = (i : ℕ) + l → B₁.g i j = B₂.g i j) :
    B₁.upperFactor l = B₂.upperFactor l := by
  rw [upperFactor_eq_slots B₁ hl, upperFactor_eq_slots B₂ hl]
  refine biupp_congr_active (fun q hq ↦ ?_) (fun q _ ↦ ?_)
  · rw [ite_eq_left ⟨Nat.zero_le _, hq⟩, ite_eq_left ⟨Nat.zero_le _, hq⟩]
    dsimp [upperSlotBar]; split_ifs with hp <;> [exact hbar _ _ (by dsimp; omega); rfl]
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    dsimp [upperSlotOff]; split_ifs with hp <;> [exact hg _ _ (by dsimp; omega); rfl]

private structure StepLowerScalars where (xb'₀ x'₀ xb'₁ x'₁ u'₀ v'₀ u'₁ : ℝ)

private def mkStepLower (w₀ z₁ ux₀ vxb₁ x₀ x₁ : ℝ) (ρ : RoundEnv) : StepLowerScalars :=
  { xb'₀ := if w₀ ≠ 0 then 1 else if x₀ = 0 then 1 else 0
    x'₀ := if w₀ ≠ 0 then flDiv ux₀ w₀ (ρ.pert 8) else if x₀ = 0 then 0 else ux₀
    xb'₁ := if z₁ ≠ 0 then 1 else if x₁ = 0 then 1 else 0
    x'₁ := if z₁ ≠ 0 then flDiv x₁ z₁ (ρ.pert 9) else if x₁ = 0 then 0 else x₁
    u'₀ := if w₀ ≠ 0 then w₀ else if x₀ = 0 then 0 else 1
    v'₀ := if w₀ ≠ 0 then vxb₁ else if x₀ = 0 then vxb₁ else 0
    u'₁ := if z₁ ≠ 0 then z₁ else if x₁ = 0 then 0 else 1 }

private def calcStepLowerFL (u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : ℝ) (ρ : RoundEnv) : StepLowerScalars :=
  let p₀ := flMul u₀ xb₀ (ρ.pert 0); let p₁ := flMul v₀ x₀ (ρ.pert 1)
  let w₀ := flAdd p₀ p₁ (ρ.pert 2); let ux₁ := flMul u₁ xb₁ (ρ.pert 3)
  let z₁ := if w₀ ≠ 0 then flDiv (flMul ux₁ p₀ (ρ.pert 4)) w₀ (ρ.pert 5) else ux₁
  mkStepLower w₀ z₁ (flMul u₁ x₀ (ρ.pert 6)) (flMul v₀ xb₁ (ρ.pert 7)) x₀ x₁ ρ

private lemma calcStepLowerFL_unit_and_zero (u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : ℝ) (ρ : RoundEnv) :
    let s := calcStepLowerFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ ρ
    (s.xb'₀ = 0 ∨ s.xb'₀ = 1) ∧ (s.xb'₁ = 0 ∨ s.xb'₁ = 1) ∧
      (x₀ = 0 → s.xb'₀ = 1 ∧ s.x'₀ = 0) ∧ (x₁ = 0 → s.xb'₁ = 1 ∧ s.x'₁ = 0) := by
  classical dsimp [calcStepLowerFL, mkStepLower]
  refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · subst hx; simp [flMul_def, flDiv_def]
  · subst hx; simp [flDiv_def]

private lemma calcStepLowerFL_zero_eqns {u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hu₁ : 0 ≤ u₁)
    (hxb₀ : 0 ≤ xb₀) (hx₀ : 0 ≤ x₀) (hxb₁ : 0 ≤ xb₁) (hx₁ : 0 ≤ x₁) :
    let s := calcStepLowerFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ RoundEnv.zero
    0 ≤ s.xb'₀ ∧ 0 ≤ s.x'₀ ∧ 0 ≤ s.xb'₁ ∧ 0 ≤ s.x'₁ ∧ 0 ≤ s.u'₀ ∧ 0 ≤ s.v'₀ ∧ 0 ≤ s.u'₁ ∧
      s.xb'₀ * s.u'₀ = u₀ * xb₀ + v₀ * x₀ ∧ s.x'₀ * s.u'₀ = u₁ * x₀ ∧
      s.xb'₀ * s.v'₀ = v₀ * xb₁ ∧ s.x'₀ * s.v'₀ + s.xb'₁ * s.u'₁ = u₁ * xb₁ ∧
      s.x'₁ * s.u'₁ = x₁ := by
  classical
  let w₀ := u₀ * xb₀ + v₀ * x₀
  let z₁ : ℝ := if w₀ ≠ 0 then u₁ * xb₁ * (u₀ * xb₀) / w₀ else u₁ * xb₁
  have hw₀ : 0 ≤ w₀ := add_nonneg (mul_nonneg hu₀ hxb₀) (mul_nonneg hv₀ hx₀)
  set s := calcStepLowerFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ RoundEnv.zero
  have hs_def : s = mkStepLower w₀ z₁ (u₁ * x₀) (v₀ * xb₁) x₀ x₁ RoundEnv.zero := by
    simp [s, calcStepLowerFL, w₀, z₁]
  rw [hs_def]; dsimp [mkStepLower]; simp only [RoundEnv.zero_pert, flDiv_zero_pert]
  have h0 : 0 ≤ (if w₀ ≠ 0 then (1 : ℝ) else if x₀ = 0 then 1 else 0) ∧
      0 ≤ (if w₀ ≠ 0 then u₁ * x₀ / w₀ else if x₀ = 0 then 0 else u₁ * x₀) ∧
      0 ≤ (if w₀ ≠ 0 then w₀ else if x₀ = 0 then 0 else 1) ∧
      0 ≤ (if w₀ ≠ 0 then v₀ * xb₁ else if x₀ = 0 then v₀ * xb₁ else 0) ∧ 0 ≤ z₁ ∧
      (if w₀ ≠ 0 then 1 else if x₀ = 0 then 1 else 0) *
        (if w₀ ≠ 0 then w₀ else if x₀ = 0 then 0 else 1) = w₀ ∧
      (if w₀ ≠ 0 then u₁ * x₀ / w₀ else if x₀ = 0 then 0 else u₁ * x₀) *
        (if w₀ ≠ 0 then w₀ else if x₀ = 0 then 0 else 1) = u₁ * x₀ ∧
      (if w₀ ≠ 0 then 1 else if x₀ = 0 then 1 else 0) *
        (if w₀ ≠ 0 then v₀ * xb₁ else if x₀ = 0 then v₀ * xb₁ else 0) = v₀ * xb₁ ∧
      z₁ + (if w₀ ≠ 0 then u₁ * x₀ / w₀ else if x₀ = 0 then 0 else u₁ * x₀) *
        (if w₀ ≠ 0 then v₀ * xb₁ else if x₀ = 0 then v₀ * xb₁ else 0) = u₁ * xb₁ := by
    dsimp [z₁, w₀]; by_cases hw : u₀ * xb₀ + v₀ * x₀ = 0
    · simp only [hw, not_true_eq_false, ↓reduceIte]
      have hvx : v₀ * x₀ = 0 := by linarith [mul_nonneg hu₀ hxb₀, mul_nonneg hv₀ hx₀]
      by_cases hx : x₀ = 0
      · simp [hx, zero_le_one, mul_nonneg hv₀ hxb₁, mul_nonneg hu₁ hxb₁]
      · simp [hx, (mul_eq_zero.mp hvx).resolve_right hx, zero_le_one, mul_nonneg hu₁ hx₀,
          mul_nonneg hu₁ hxb₁]
    · simp only [hw, not_false_eq_true, ↓reduceIte]
      refine ⟨zero_le_one, div_nonneg (mul_nonneg hu₁ hx₀) hw₀, hw₀, mul_nonneg hv₀ hxb₁,
        div_nonneg (mul_nonneg (mul_nonneg hu₁ hxb₁) (mul_nonneg hu₀ hxb₀)) hw₀,
        one_mul _, div_mul_cancel₀ _ hw, one_mul _, ?_⟩
      exact (by ring : _ = u₁ * xb₁ * (u₀ * xb₀ + v₀ * x₀) / (u₀ * xb₀ + v₀ * x₀)).trans
        (mul_div_cancel_right₀ _ hw)
  obtain ⟨hxb0, hx0, hu0, hv0, hz1, eq1, eq2, eq3, eqz⟩ := h0
  have h1 : 0 ≤ (if z₁ ≠ 0 then (1 : ℝ) else if x₁ = 0 then 1 else 0) ∧
      0 ≤ (if z₁ ≠ 0 then x₁ / z₁ else if x₁ = 0 then 0 else x₁) ∧
      0 ≤ (if z₁ ≠ 0 then z₁ else if x₁ = 0 then 0 else 1) ∧
      (if z₁ ≠ 0 then (1 : ℝ) else if x₁ = 0 then 1 else 0) *
        (if z₁ ≠ 0 then z₁ else if x₁ = 0 then 0 else 1) = z₁ ∧
      (if z₁ ≠ 0 then x₁ / z₁ else if x₁ = 0 then 0 else x₁) *
        (if z₁ ≠ 0 then z₁ else if x₁ = 0 then 0 else 1) = x₁ := by
    by_cases hz : z₁ = 0
    · simp only [ne_eq, hz, not_true_eq_false, ↓reduceIte]
      by_cases hx : x₁ = 0 <;> simp [hx, zero_le_one, hx₁]
    · simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
      exact ⟨zero_le_one, div_nonneg hx₁ hz1, hz1, one_mul _, div_mul_cancel₀ _ hz⟩
  exact ⟨hxb0, hx0, h1.1, h1.2.1, hu0, hv0, h1.2.2.1, eq1, eq2, eq3, by linarith [h1.2.2.2.1],
    h1.2.2.2.2⟩

private lemma calcStepLowerFL_posScale {μ : ℝ} {ρ : RoundEnv} (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ u₀' v₀' u₁' xb₀' x₀' xb₁' x₁' : ℝ}
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hxb₀ : 0 ≤ xb₀) (hx₀ : 0 ≤ x₀)
    (hxb₀_eq : xb₀' = xb₀) (hxb₁_eq : xb₁' = xb₁)
    (hpu₀ : PosScale u₀ u₀') (hpv₀ : PosScale v₀ v₀') (hpu₁ : PosScale u₁ u₁')
    (hpx₀ : PosScale x₀ x₀') (hpx₁ : PosScale x₁ x₁') :
    let s := calcStepLowerFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ RoundEnv.zero
    let s' := calcStepLowerFL u₀' v₀' u₁' xb₀' x₀' xb₁' x₁' ρ
    s'.xb'₀ = s.xb'₀ ∧ s'.xb'₁ = s.xb'₁ ∧ PosScale s.x'₀ s'.x'₀ ∧ PosScale s.x'₁ s'.x'₁ ∧
      PosScale s.u'₀ s'.u'₀ ∧ PosScale s.v'₀ s'.v'₀ ∧ PosScale s.u'₁ s'.u'₁ := by
  classical subst hxb₀_eq hxb₁_eq
  have hp₀ := hpu₀.flMul (.refl xb₀') (hρ.apply 0) hμ1
  have hp₁ := hpv₀.flMul hpx₀ (hρ.apply 1) hμ1
  have hw := PosScale.flAdd (mul_nonneg hu₀ hxb₀) (mul_nonneg hv₀ hx₀) hp₀ hp₁ (hρ.apply 2) hμ1
  have hux₁ := hpu₁.flMul (.refl xb₁') (hρ.apply 3) hμ1
  have hz := PosScale.ite hw.ne_zero_iff
    ((hux₁.flMul hp₀ (hρ.apply 4) hμ1).flDiv hw (hρ.apply 5) hμ1) hux₁
  have hux₀ := hpu₁.flMul hpx₀ (hρ.apply 6) hμ1
  have hvxb₁ := hpv₀.flMul (.refl xb₁') (hρ.apply 7) hμ1
  dsimp only [calcStepLowerFL, mkStepLower]
  simp only [RoundEnv.zero_pert, flMul_zero_pert, flAdd_zero_pert, flDiv_zero_pert]
  exact ⟨ite2_eq_of_iff hw.ne_zero_iff hpx₀.eq_zero_iff 1 1 0,
    ite2_eq_of_iff hz.ne_zero_iff hpx₁.eq_zero_iff 1 1 0,
    PosScale.ite hw.ne_zero_iff (hux₀.flDiv hw (hρ.apply 8) hμ1)
      (PosScale.ite hpx₀.eq_zero_iff (.refl 0) hux₀),
    PosScale.ite hz.ne_zero_iff (hpx₁.flDiv hz (hρ.apply 9) hμ1)
      (PosScale.ite hpx₁.eq_zero_iff (.refl 0) hpx₁),
    PosScale.ite hw.ne_zero_iff hw (PosScale.ite hpx₀.eq_zero_iff (.refl 0) (.refl 1)),
    PosScale.ite hw.ne_zero_iff hvxb₁ (PosScale.ite hpx₀.eq_zero_iff hvxb₁ (.refl 0)),
    PosScale.ite hz.ne_zero_iff hz (PosScale.ite hpx₁.eq_zero_iff (.refl 0) (.refl 1))⟩

private lemma calcStepLowerFL_pert {μ : ℝ} {ρ : RoundEnv} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hρ : ρ.BoundedBy μ) (u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : ℝ) :
    let uT := u₀ * (1 + ρ.pert 0); let vT := v₀ * (1 + ρ.pert 1)
    let sT := calcStepLowerFL uT vT u₁ xb₀ x₀ xb₁ x₁ RoundEnv.zero
    let sH := calcStepLowerFL u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ ρ
    RelApprox 1 μ u₀ uT ∧ RelApprox 1 μ v₀ vT ∧ sH.xb'₀ = sT.xb'₀ ∧ sH.xb'₁ = sT.xb'₁ ∧
      RelApprox 5 μ sT.x'₀ sH.x'₀ ∧ RelApprox 5 μ sT.x'₁ sH.x'₁ ∧
      RelApprox 4 μ sT.u'₀ sH.u'₀ ∧ RelApprox 4 μ sT.v'₀ sH.v'₀ ∧ RelApprox 4 μ sT.u'₁ sH.u'₁ := by
  classical intro uT vT sT sH
  have huT : RelApprox 1 μ u₀ uT := relApprox_one_round hμ0 hμ1 (hρ.apply 0)
  have hvT : RelApprox 1 μ v₀ vT := relApprox_one_round hμ0 hμ1 (hρ.apply 1)
  let p₀ := flMul u₀ xb₀ (ρ.pert 0); let p₁ := flMul v₀ x₀ (ρ.pert 1)
  have hp₀ : uT * xb₀ = p₀ := by dsimp [uT, p₀]; rw [flMul_def]; ring
  have hp₁ : vT * x₀ = p₁ := by dsimp [vT, p₁]; rw [flMul_def]; ring
  let wT := p₀ + p₁; let wH := flAdd p₀ p₁ (ρ.pert 2)
  have hw_rel : RelApprox 1 μ wT wH := by
    dsimp [wT, wH]; rw [flAdd_def]; exact relApprox_one_round hμ0 hμ1 (hρ.apply 2)
  have hw_iff : wH ≠ 0 ↔ wT ≠ 0 := not_congr (relApprox_eq_zero_iff hμ1 hw_rel)
  let ux₁T := u₁ * xb₁; let ux₁H := flMul u₁ xb₁ (ρ.pert 3)
  have hux₁ : RelApprox 1 μ ux₁T ux₁H := by
    dsimp [ux₁T, ux₁H]; rw [flMul_def]; exact relApprox_one_round hμ0 hμ1 (hρ.apply 3)
  let zT : ℝ := if wT ≠ 0 then ux₁T * p₀ / wT else ux₁T
  let zH : ℝ := if wH ≠ 0 then flDiv (flMul ux₁H p₀ (ρ.pert 4)) wH (ρ.pert 5) else ux₁H
  have hz_rel : RelApprox 4 μ zT zH := by
    refine relApprox_ite hw_iff ?_ (relApprox_mono (by omega) hμ0 hμ1 hux₁)
    rw [flDiv_def, flMul_def]
    have hnum : RelApprox 2 μ (ux₁T * p₀) (ux₁H * p₀ * (1 + ρ.pert 4)) := by
      simpa using relApprox_trans hμ1 (relApprox_mul hμ1 hux₁ (relApprox_refl μ p₀))
        (relApprox_one_round hμ0 hμ1 (hρ.apply 4))
    exact relApprox_trans hμ1 (relApprox_div hμ1 hnum hw_rel)
      (relApprox_one_round hμ0 hμ1 (hρ.apply 5))
  have hz_iff : zH ≠ 0 ↔ zT ≠ 0 := not_congr (relApprox_eq_zero_iff hμ1 hz_rel)
  have hvxb : RelApprox 2 μ (vT * xb₁) (flMul v₀ xb₁ (ρ.pert 7)) := by
    have h1 : RelApprox 1 μ (vT * xb₁) (v₀ * xb₁) := by
      simpa using relApprox_mul hμ1 (relApprox_symm hμ1 hvT) (relApprox_refl μ xb₁)
    rw [flMul_def]; exact relApprox_trans hμ1 h1 (relApprox_one_round hμ0 hμ1 (hρ.apply 7))
  have hux₀ : RelApprox 1 μ (u₁ * x₀) (flMul u₁ x₀ (ρ.pert 6)) := by
    rw [flMul_def]; exact relApprox_one_round hμ0 hμ1 (hρ.apply 6)
  have hsT : sT = mkStepLower wT zT (u₁ * x₀) (vT * xb₁) x₀ x₁ RoundEnv.zero := by
    dsimp [sT, calcStepLowerFL, wT, zT, ux₁T]; simp [hp₀, hp₁]
  have hsH : sH = mkStepLower wH zH (flMul u₁ x₀ (ρ.pert 6)) (flMul v₀ xb₁ (ρ.pert 7)) x₀ x₁ ρ :=
    rfl
  rw [hsT, hsH]; dsimp only [mkStepLower]; simp only [RoundEnv.zero_pert, flDiv_zero_pert]
  refine ⟨huT, hvT, ite2_eq_of_iff hw_iff Iff.rfl 1 1 0, ite2_eq_of_iff hz_iff Iff.rfl 1 1 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine relApprox_ite hw_iff ?_
      (relApprox_ite Iff.rfl (relApprox_mono (by omega) hμ0 hμ1 (relApprox_refl μ 0))
        (relApprox_mono (by omega) hμ0 hμ1 hux₀))
    rw [flDiv_def]; exact relApprox_mono (by omega) hμ0 hμ1
      (relApprox_trans hμ1 (relApprox_div hμ1 hux₀ hw_rel)
        (relApprox_one_round hμ0 hμ1 (hρ.apply 8)))
  · refine relApprox_ite hz_iff ?_ (relApprox_mono (by omega) hμ0 hμ1 (relApprox_refl μ _))
    rw [flDiv_def]
    have hdiv : RelApprox 4 μ (x₁ / zT) (x₁ / zH) := by
      simpa using relApprox_div hμ1 (relApprox_refl μ x₁) hz_rel
    exact relApprox_trans hμ1 hdiv (relApprox_one_round hμ0 hμ1 (hρ.apply 9))
  · exact relApprox_ite hw_iff (relApprox_mono (by omega) hμ0 hμ1 hw_rel)
      (relApprox_mono (by omega) hμ0 hμ1 (relApprox_refl μ _))
  · exact relApprox_ite hw_iff (relApprox_mono (by omega) hμ0 hμ1 hvxb)
      (relApprox_ite Iff.rfl (relApprox_mono (by omega) hμ0 hμ1 hvxb)
        (relApprox_mono (by omega) hμ0 hμ1 (relApprox_refl μ 0)))
  · exact relApprox_ite hz_iff hz_rel (relApprox_mono (by omega) hμ0 hμ1 (relApprox_refl μ _))

/-- Floating-point pass-through step commuting `elemUpp2 n p u₀ v₀ u₁` rightward past
`B.lowerFactor k`. -/
def stepElemUpp2LowerFL {n m : ℕ} (p k : ℕ) (st : ℝ × ℝ × ℝ) (B : BDRep n m ℝ)
    (ρ : RoundEnv) : BDRep n m ℝ × (ℝ × ℝ × ℝ) :=
  let s := calcStepLowerFL st.1 st.2.1 st.2.2
    (lowerSlotBar B k p) (lowerSlotOff B k p)
    (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1)) (ρ.sub 0)
  ({ gBar := of fun (i : Fin n) (j : Fin m) ↦
       if (i : ℕ) = (j : ℕ) + k then
         if (i : ℕ) = p + 1 then s.xb'₀ else if (i : ℕ) = p + 2 then s.xb'₁ else B.gBar i j
       else B.gBar i j
     g := of fun (i : Fin n) (j : Fin m) ↦
       if (i : ℕ) = (j : ℕ) + k then
         if (i : ℕ) = p then flMul st.1 (B.g i j) ((ρ.sub 1).pert j)
         else if (i : ℕ) = p + 1 then s.x'₀
         else if (i : ℕ) = p + 2 then s.x'₁ else B.g i j
       else B.g i j }, (s.u'₀, s.v'₀, s.u'₁))

lemma stepElemUpp2LowerFL_unit {n m p k : ℕ} (st : ℝ × ℝ × ℝ) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (stepElemUpp2LowerFL p k st B ρ).1.IsUnitNormalized := fun i j hij ↦ by
  obtain ⟨h0, h1, _, _⟩ := calcStepLowerFL_unit_and_zero st.1 st.2.1 st.2.2
    (lowerSlotBar B k p) (lowerSlotOff B k p) (lowerSlotBar B k (p + 1))
    (lowerSlotOff B k (p + 1)) (ρ.sub 0)
  dsimp [stepElemUpp2LowerFL]; split_ifs; exacts [h0, h1, hB i j hij, hB i j hij]

lemma stepElemUpp2LowerFL_zero_eq {n m p k : ℕ} (hp1 : p + 1 < n) (hk1 : 1 ≤ k)
    (st : ℝ × ℝ × ℝ) {B : BDRep n m ℝ}
    (hu₀ : 0 ≤ st.1) (hv₀ : 0 ≤ st.2.1) (hu₁ : 0 ≤ st.2.2) (hB : B.IsNonneg) :
    let res := stepElemUpp2LowerFL p k st B RoundEnv.zero
    res.1.IsNonneg ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ 0 ≤ res.2.2.2 ∧
      elemUpp2 n p st.1 st.2.1 st.2.2 * B.lowerFactor k =
        res.1.lowerFactor k * elemUpp2 n p res.2.1 res.2.2.1 res.2.2.2 := by
  set res := stepElemUpp2LowerFL p k st B RoundEnv.zero
  set s := calcStepLowerFL st.1 st.2.1 st.2.2
    (lowerSlotBar B k p) (lowerSlotOff B k p)
    (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1)) RoundEnv.zero
  obtain ⟨_, _, hsupp0, hsupp1⟩ := calcStepLowerFL_unit_and_zero st.1 st.2.1 st.2.2
    (lowerSlotBar B k p) (lowerSlotOff B k p) (lowerSlotBar B k (p + 1))
    (lowerSlotOff B k (p + 1)) RoundEnv.zero
  obtain ⟨hxb0_nn, hx0_nn, hxb1_nn, hx1_nn, hu0_nn, hv0_nn, hu1_nn,
    h_pp, h_p1p, h_pp1, h_p1p1, h_p2p1⟩ := calcStepLowerFL_zero_eqns hu₀ hv₀ hu₁
      (lowerSlot_nonneg hB hk1 p).1 (lowerSlot_nonneg hB hk1 p).2
      (lowerSlot_nonneg hB hk1 (p + 1)).1 (lowerSlot_nonneg hB hk1 (p + 1)).2
  have hres_u0 : res.2.1 = s.u'₀ := by simp [res, stepElemUpp2LowerFL, s]
  have hres_v0 : res.2.2.1 = s.v'₀ := by simp [res, stepElemUpp2LowerFL, s]
  have hres_u1 : res.2.2.2 = s.u'₁ := by simp [res, stepElemUpp2LowerFL, s]
  have hgBar : ∀ (i : Fin n) (j : Fin m), res.1.gBar i j = if (i : ℕ) = (j : ℕ) + k then
      if (i : ℕ) = p + 1 then s.xb'₀ else if (i : ℕ) = p + 2 then s.xb'₁ else B.gBar i j
    else B.gBar i j := fun _ _ ↦ by
    dsimp [res, stepElemUpp2LowerFL, s]; simp only [RoundEnv.sub_zero]
  have hg : ∀ (i : Fin n) (j : Fin m), res.1.g i j = if (i : ℕ) = (j : ℕ) + k then
      if (i : ℕ) = p then st.1 * B.g i j else if (i : ℕ) = p + 1 then s.x'₀
      else if (i : ℕ) = p + 2 then s.x'₁ else B.g i j
    else B.g i j := fun _ _ ↦ by
    dsimp [res, stepElemUpp2LowerFL, s]
    simp only [RoundEnv.sub_zero, RoundEnv.zero_pert, flMul_zero_pert]
  refine ⟨⟨fun i j hij ↦ by
      rw [hgBar]; split_ifs; exacts [hxb0_nn, hxb1_nn, hB.1 i j hij, hB.1 i j hij],
    fun i j ↦ by
      rw [hg]; split_ifs; exacts [mul_nonneg hu₀ (hB.2 i j), hx0_nn, hx1_nn, hB.2 i j, hB.2 i j]⟩,
    hres_u0 ▸ hu0_nn, hres_v0 ▸ hv0_nn, hres_u1 ▸ hu1_nn, ?_⟩
  let xbOut : ℕ → ℝ := fun q ↦
    if q = p then s.xb'₀ else if q = p + 1 then s.xb'₁ else lowerSlotBar B k q
  let xOut : ℕ → ℝ := fun q ↦ if q + 1 = p then st.1 * lowerSlotOff B k q
    else if q = p then s.x'₀ else if q = p + 1 then s.x'₁ else lowerSlotOff B k q
  have hLf : res.1.lowerFactor k = bilow n 0 n xbOut xOut := by
    rw [res.1.lowerFactor_eq_bilow_zero hk1]
    refine bilow_congr_active (fun q hq ↦ ?_) (fun q _ ↦ ?_)
    · rw [ite_eq_left ⟨Nat.zero_le _, hq⟩, ite_eq_left ⟨Nat.zero_le _, hq⟩]
      by_cases ha : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1
      · rw [dite_eq_left ha, hgBar]; dsimp only [xbOut, lowerSlotBar]
        rw [ite_eq_left (by omega), dite_eq_left ha]
        split_ifs <;> first | rfl | omega
      · rw [dite_eq_right ha]; dsimp only [xbOut, lowerSlotBar]
        by_cases hqp : q = p
        · subst hqp; rw [ite_eq_left rfl]; exact (hsupp0 (dite_eq_right ha)).1.symm
        by_cases hqp1 : q = p + 1
        · subst hqp1; rw [ite_eq_right (by omega), ite_eq_left rfl]
          exact (hsupp1 (dite_eq_right ha)).1.symm
        rw [ite_eq_right hqp, ite_eq_right hqp1, dite_eq_right ha]
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
      by_cases ha : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1
      · rw [dite_eq_left ha, hg]; dsimp only [xOut, lowerSlotOff]
        rw [ite_eq_left (by omega), dite_eq_left ha]
        split_ifs <;> first | rfl | omega
      · rw [dite_eq_right ha]; dsimp only [xOut, lowerSlotOff]
        by_cases hqm1 : q + 1 = p; · rw [ite_eq_left hqm1, dite_eq_right ha, mul_zero]
        by_cases hqp : q = p
        · subst hqp; rw [ite_eq_right hqm1, ite_eq_left rfl]
          exact (hsupp0 (dite_eq_right ha)).2.symm
        by_cases hqp1 : q = p + 1
        · subst hqp1; rw [ite_eq_right hqm1, ite_eq_right hqp, ite_eq_left rfl]
          exact (hsupp1 (dite_eq_right ha)).2.symm
        rw [ite_eq_right hqm1, ite_eq_right hqp, ite_eq_right hqp1, dite_eq_right ha]
  rw [lowerFactor_eq_slots B hk1, hLf, hres_u0, hres_v0, hres_u1]
  ext i j; rw [elemUpp2_mul_apply hp1, mul_elemUpp2_apply hp1]
  simp only [bilow_zero_self_apply]; dsimp only [xbOut, xOut]
  split_ifs <;> try (exfalso; omega)
  all_goals try simp only [mul_zero, zero_mul, add_zero, zero_add]
  all_goals (first
    | (rw [show (i : ℕ) = p by omega, show (j : ℕ) = p by omega]; exact h_pp.symm)
    | (rw [show (j : ℕ) = p by omega]; exact h_p1p.symm)
    | exact h_pp1.symm
    | (rw [show (i : ℕ) = p + 1 by omega]; exact h_p1p1.symm)
    | (rw [show (j : ℕ) = p + 1 by omega]; exact h_p2p1.symm))

lemma stepElemUpp2LowerFL_spec {n m p k : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (hp1 : p + 1 < n) (hk1 : 1 ≤ k)
    {st₀ st : ℝ × ℝ × ℝ} {B₀ B : BDRep n m ℝ}
    (hu₀0 : 0 ≤ st₀.1) (hv₀0 : 0 ≤ st₀.2.1) (hu₁0 : 0 ≤ st₀.2.2) (hB₀ : B₀.IsNonneg)
    (hps : BDRep.PosScaled B₀ B)
    (hpsu₀ : PosScale st₀.1 st.1) (hpsv₀ : PosScale st₀.2.1 st.2.1)
    (hpsu₁ : PosScale st₀.2.2 st.2.2) :
    let res₀ := stepElemUpp2LowerFL p k st₀ B₀ RoundEnv.zero
    let res := stepElemUpp2LowerFL p k st B ρ
    (∀ k', 1 ≤ k' → k' ≠ k → res.1.lowerFactor k' = B.lowerFactor k') ∧
      res.1.diagFactor = B.diagFactor ∧ (∀ l, 1 ≤ l → res.1.upperFactor l = B.upperFactor l) ∧
      res₀.1.IsNonneg ∧ 0 ≤ res₀.2.1 ∧ 0 ≤ res₀.2.2.1 ∧ 0 ≤ res₀.2.2.2 ∧
      BDRep.PosScaled res₀.1 res.1 ∧
      PosScale res₀.2.1 res.2.1 ∧ PosScale res₀.2.2.1 res.2.2.1 ∧ PosScale res₀.2.2.2 res.2.2.2 ∧
      HasRelMinorPerturb (stepRelBound 25 μ)
        (elemUpp2 n p st.1 st.2.1 st.2.2 * B.lowerFactor k)
        (res.1.lowerFactor k * elemUpp2 n p res.2.1 res.2.2.1 res.2.2.2) := by
  intro res₀ res
  have hB : B.IsNonneg := hps.isNonneg hB₀
  have hu₀ : 0 ≤ st.1 := hpsu₀.nonneg hu₀0
  have hv₀ : 0 ≤ st.2.1 := hpsv₀.nonneg hv₀0
  have hu₁ : 0 ≤ st.2.2 := hpsu₁.nonneg hu₁0
  obtain ⟨hB0_nn, h0u0, h0v0, h0u1, _⟩ :=
    stepElemUpp2LowerFL_zero_eq hp1 hk1 st₀ hu₀0 hv₀0 hu₁0 hB₀
  obtain ⟨huT_r, hvT_r, hxb0_eq, hxb1_eq, hx0_r, hx1_r, hu0_r, hv0_r, hu1_r⟩ :=
    calcStepLowerFL_pert hμ0 hμ1 (hρ.sub 0) st.1 st.2.1 st.2.2
      (lowerSlotBar B k p) (lowerSlotOff B k p)
      (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1))
  let uT := st.1 * (1 + (ρ.sub 0).pert 0); let vT := st.2.1 * (1 + (ρ.sub 0).pert 1)
  set resT := stepElemUpp2LowerFL p k (uT, vT, st.2.2) B RoundEnv.zero
  obtain ⟨hBT_nn, htu0, htv0, htu1, hBT_eq⟩ := stepElemUpp2LowerFL_zero_eq hp1 hk1
    (uT, vT, st.2.2) (relApprox_nonneg hμ1 hu₀ huT_r) (relApprox_nonneg hμ1 hv₀ hvT_r) hu₁ hB
  have hbar_eq : ∀ q, lowerSlotBar B k q = lowerSlotBar B₀ k q := fun q ↦ by
    dsimp [lowerSlotBar]; split_ifs; exacts [hps.1 _ _, rfl]
  have hoff_ps : ∀ q, PosScale (lowerSlotOff B₀ k q) (lowerSlotOff B k q) := fun q ↦ by
    dsimp [lowerSlotOff]; split_ifs; exacts [hps.2 _ _, .refl 0]
  obtain ⟨hps_xb0, hps_xb1, hps_x0, hps_x1, hps_u0, hps_v0, hps_u1⟩ :=
    calcStepLowerFL_posScale hμ1 (hρ.sub 0) hu₀0 hv₀0
      (lowerSlot_nonneg hB₀ hk1 p).1 (lowerSlot_nonneg hB₀ hk1 p).2
      (hbar_eq p) (hbar_eq (p + 1)) hpsu₀ hpsv₀ hpsu₁ (hoff_ps p) (hoff_ps (p + 1))
  have hgBarT : ∀ i j, res.1.gBar i j = resT.1.gBar i j := fun i j ↦ by
    dsimp [res, resT, stepElemUpp2LowerFL]; simp only [RoundEnv.sub_zero]
    split_ifs <;> first | exact hxb0_eq | exact hxb1_eq | rfl
  refine ⟨fun k' hk1' _ ↦ lowerFactor_congr_band hk1'
      (fun i j _ ↦ by
        change (if (i : ℕ) = (j : ℕ) + k then _ else _) = _; exact ite_eq_right (by omega))
      (fun i j _ ↦ by
        change (if (i : ℕ) = (j : ℕ) + k then _ else _) = _; exact ite_eq_right (by omega)),
    diagFactor_congr_band (fun i j _ ↦ by
      change (if (i : ℕ) = (j : ℕ) + k then _ else _) = _; exact ite_eq_right (by omega)),
    fun l hl1 ↦ upperFactor_congr_band hl1
      (fun i j _ ↦ by
        change (if (i : ℕ) = (j : ℕ) + k then _ else _) = _; exact ite_eq_right (by omega))
      (fun i j _ ↦ by
        change (if (i : ℕ) = (j : ℕ) + k then _ else _) = _; exact ite_eq_right (by omega)),
    hB0_nn, h0u0, h0v0, h0u1,
    ⟨fun i j ↦ by
        dsimp [res, res₀, stepElemUpp2LowerFL]; simp only [RoundEnv.sub_zero]
        split_ifs; exacts [hps_xb0, hps_xb1, hps.1 i j, hps.1 i j],
      fun i j ↦ by
        dsimp [res, res₀, stepElemUpp2LowerFL]
        simp only [RoundEnv.sub_zero, RoundEnv.zero_pert, flMul_zero_pert]
        split_ifs
        · exact hpsu₀.flMul (hps.2 i j) ((hρ.sub 1).apply j) hμ1
        · exact hps_x0
        · exact hps_x1
        · exact hps.2 i j
        · exact hps.2 i j⟩,
    by dsimp [res, res₀, stepElemUpp2LowerFL]; simp only [RoundEnv.sub_zero]; exact hps_u0,
    by dsimp [res, res₀, stepElemUpp2LowerFL]; simp only [RoundEnv.sub_zero]; exact hps_v0,
    by dsimp [res, res₀, stepElemUpp2LowerFL]; simp only [RoundEnv.sub_zero]; exact hps_u1, ?_⟩
  have h_in : HasRelMinorPerturb (stepRelBound 2 μ)
      (elemUpp2 n p st.1 st.2.1 st.2.2 * B.lowerFactor k)
      (elemUpp2 n p uT vT st.2.2 * B.lowerFactor k) := by
    have hm := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
      (isTotallyNonnegRect_elemUpp2 n p hu₀ hv₀ hu₁) (lowerFactor_isTotallyNonnegRect hB hk1)
      (hasRelMinorPerturb_elemUpp2 n p hμ0 hμ1 hu₀ hv₀ hu₁ huT_r hvT_r
        (relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (relApprox_refl μ st.2.2)))
      (refl_step μ (B.lowerFactor k))
    rwa [Nat.add_zero] at hm
  have hgT_apply : ∀ (i : Fin n) (j : Fin m),
      resT.1.g i j =
        if (i : ℕ) = (j : ℕ) + k then
          if (i : ℕ) = p then uT * B.g i j
          else if (i : ℕ) = p + 1 then
            (calcStepLowerFL uT vT st.2.2 (lowerSlotBar B k p) (lowerSlotOff B k p)
              (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1)) RoundEnv.zero).x'₀
          else if (i : ℕ) = p + 2 then
            (calcStepLowerFL uT vT st.2.2 (lowerSlotBar B k p) (lowerSlotOff B k p)
              (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1)) RoundEnv.zero).x'₁
          else B.g i j
        else B.g i j := fun _ _ ↦ by
    dsimp [resT, stepElemUpp2LowerFL]
    simp only [RoundEnv.sub_zero, RoundEnv.zero_pert, flMul_zero_pert]
  have hgH_apply : ∀ (i : Fin n) (j : Fin m),
      res.1.g i j =
        if (i : ℕ) = (j : ℕ) + k then
          if (i : ℕ) = p then flMul st.1 (B.g i j) ((ρ.sub 1).pert j)
          else if (i : ℕ) = p + 1 then
            (calcStepLowerFL st.1 st.2.1 st.2.2 (lowerSlotBar B k p) (lowerSlotOff B k p)
              (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1)) (ρ.sub 0)).x'₀
          else if (i : ℕ) = p + 2 then
            (calcStepLowerFL st.1 st.2.1 st.2.2 (lowerSlotBar B k p) (lowerSlotOff B k p)
              (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1)) (ρ.sub 0)).x'₁
          else B.g i j
        else B.g i j := fun _ _ ↦ rfl
  have hLf_pert : HasRelMinorPerturb (stepRelBound 15 μ)
      (resT.1.lowerFactor k) (res.1.lowerFactor k) := by
    rw [lowerFactor_eq_slots resT.1 hk1, lowerFactor_eq_slots res.1 hk1]
    refine (hasRelMinorPerturb_bilow_window n (p - 1) (min n (p + 2)) (by omega)
      (Nat.min_le_left _ _) hμ0 hμ1 (k := 5)
      (lowerSlotBar resT.1 k) (lowerSlotOff resT.1 k) (lowerSlotBar res.1 k) (lowerSlotOff res.1 k)
      (fun q _ ↦ (lowerSlot_nonneg hBT_nn hk1 q).1) (fun q _ ↦ (lowerSlot_nonneg hBT_nn hk1 q).2)
      (fun q _ _ ↦ by dsimp [lowerSlotBar]; split_ifs; exacts [hgBarT _ _, rfl])
      (fun q hq1 hout ↦ by
        dsimp [lowerSlotOff]; split_ifs with hp <;> try rfl
        rw [hgT_apply, hgH_apply]
        have hband : (⟨q + 1, hp.1⟩ : Fin n).val = (⟨q + 1 - k, hp.2.1⟩ : Fin m).val + k := by
          dsimp; have := hp.2.2; omega
        rw [ite_eq_left hband, ite_eq_left hband,
          ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)])
      (fun q _ _ ↦ by
        have heq : lowerSlotBar res.1 k q = lowerSlotBar resT.1 k q := by
          dsimp [lowerSlotBar]; split_ifs; exacts [hgBarT _ _, rfl]
        rw [heq]; exact relApprox_mono (Nat.zero_le 5) hμ0 hμ1 (relApprox_refl μ _))
      (fun q _ _ ↦ by
        dsimp [lowerSlotOff]; split_ifs with hp
        · rw [hgT_apply, hgH_apply]
          have hband : (⟨q + 1, hp.1⟩ : Fin n).val = (⟨q + 1 - k, hp.2.1⟩ : Fin m).val + k := by
            dsimp; have := hp.2.2; omega
          rw [ite_eq_left hband, ite_eq_left hband]
          by_cases hqp : (⟨q + 1, hp.1⟩ : Fin n).val = p
          · rw [ite_eq_left hqp, ite_eq_left hqp]
            have hr1 : RelApprox 1 μ (uT * B.g ⟨q + 1, hp.1⟩ ⟨q + 1 - k, hp.2.1⟩)
                (st.1 * B.g ⟨q + 1, hp.1⟩ ⟨q + 1 - k, hp.2.1⟩) := by
              have hm := relApprox_mul hμ1 (relApprox_symm hμ1 huT_r)
                (relApprox_refl μ (B.g ⟨q + 1, hp.1⟩ ⟨q + 1 - k, hp.2.1⟩))
              rwa [add_zero] at hm
            exact relApprox_mono (by omega : 2 ≤ 5) hμ0 hμ1 (by
              rw [flMul_def]
              exact relApprox_trans hμ1 hr1 (relApprox_one_round hμ0 hμ1 ((hρ.sub 1).apply _)))
          · rw [ite_eq_right hqp, ite_eq_right hqp]
            by_cases hqp1 : (⟨q + 1, hp.1⟩ : Fin n).val = p + 1
            · rw [ite_eq_left hqp1, ite_eq_left hqp1]; exact hx0_r
            · rw [ite_eq_right hqp1, ite_eq_right hqp1]
              by_cases hqp2 : (⟨q + 1, hp.1⟩ : Fin n).val = p + 2
              · rw [ite_eq_left hqp2, ite_eq_left hqp2]; exact hx1_r
              · rw [ite_eq_right hqp2, ite_eq_right hqp2]
                exact relApprox_mono (Nat.zero_le 5) hμ0 hμ1 (relApprox_refl μ _)
        · exact relApprox_mono (Nat.zero_le 5) hμ0 hμ1 (relApprox_refl μ 0))).mono
      (stepRelBound_mono_left (by omega) hμ0 hμ1)
  rw [hBT_eq] at h_in
  have hE_out : HasRelMinorPerturb (stepRelBound 8 μ)
      (elemUpp2 n p resT.2.1 resT.2.2.1 resT.2.2.2)
      (elemUpp2 n p res.2.1 res.2.2.1 res.2.2.2) := by
    change HasRelMinorPerturb (stepRelBound (2 * 4) μ) _ _
    have hu0' : RelApprox 4 μ resT.2.1 res.2.1 := by
      dsimp only [resT, res, stepElemUpp2LowerFL, uT, vT]; rw [RoundEnv.sub_zero]; exact hu0_r
    have hv0' : RelApprox 4 μ resT.2.2.1 res.2.2.1 := by
      dsimp only [resT, res, stepElemUpp2LowerFL, uT, vT]; rw [RoundEnv.sub_zero]; exact hv0_r
    have hu1' : RelApprox 4 μ resT.2.2.2 res.2.2.2 := by
      dsimp only [resT, res, stepElemUpp2LowerFL, uT, vT]; rw [RoundEnv.sub_zero]; exact hu1_r
    exact hasRelMinorPerturb_elemUpp2 n p hμ0 hμ1 htu0 htv0 htu1 hu0' hv0' hu1'
  exact h_in.trans_stepRelBound hμ0 hμ1 (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (lowerFactor_isTotallyNonnegRect hBT_nn hk1)
    (isTotallyNonnegRect_elemUpp2 n p htu0 htv0 htu1) hLf_pert hE_out)

/-- Floating-point sweep propagating `elemUpp2 n p` across descending lower bidiagonal factors
`kLo + d - 1` down to `kLo`. -/
def sweepLowerStepsFL {n m : ℕ} (p kLo : ℕ) :
    ℕ → BDRep n m ℝ × (ℝ × ℝ × ℝ) → RoundEnv → BDRep n m ℝ × (ℝ × ℝ × ℝ)
  | 0, acc, _ => acc
  | d + 1, acc, ρ =>
    sweepLowerStepsFL p kLo d (stepElemUpp2LowerFL p (kLo + d) acc.2 acc.1 (ρ.sub 0)) (ρ.sub 1)

lemma sweepLowerStepsFL_unit {n m : ℕ} (p kLo : ℕ) :
    ∀ (d : ℕ) (acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) (ρ : RoundEnv),
      acc.1.IsUnitNormalized → (sweepLowerStepsFL p kLo d acc ρ).1.IsUnitNormalized
  | 0, _, _, h => h
  | d + 1, acc, ρ, h =>
    sweepLowerStepsFL_unit p kLo d _ (ρ.sub 1) (stepElemUpp2LowerFL_unit acc.2 h (ρ.sub 0))

lemma sweepLowerStepsFL_spec {n m p kLo : ℕ} (hp1 : p + 1 < n) (hkLo : 1 ≤ kLo) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∀ (d : ℕ) (acc₀ acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) (ρ : RoundEnv),
      ρ.BoundedBy μ → kLo + d ≤ n →
      0 ≤ acc₀.2.1 → 0 ≤ acc₀.2.2.1 → 0 ≤ acc₀.2.2.2 → acc₀.1.IsNonneg →
      BDRep.PosScaled acc₀.1 acc.1 →
      PosScale acc₀.2.1 acc.2.1 → PosScale acc₀.2.2.1 acc.2.2.1 → PosScale acc₀.2.2.2 acc.2.2.2 →
      let res₀ := sweepLowerStepsFL p kLo d acc₀ RoundEnv.zero
      let res := sweepLowerStepsFL p kLo d acc ρ
      (∀ k', 1 ≤ k' → (k' < kLo ∨ kLo + d ≤ k') → res.1.lowerFactor k' = acc.1.lowerFactor k') ∧
        res.1.diagFactor = acc.1.diagFactor ∧
        (∀ l, 1 ≤ l → res.1.upperFactor l = acc.1.upperFactor l) ∧
        res₀.1.IsNonneg ∧ 0 ≤ res₀.2.1 ∧ 0 ≤ res₀.2.2.1 ∧ 0 ≤ res₀.2.2.2 ∧
        BDRep.PosScaled res₀.1 res.1 ∧
        PosScale res₀.2.1 res.2.1 ∧ PosScale res₀.2.2.1 res.2.2.1 ∧ PosScale res₀.2.2.2 res.2.2.2 ∧
        HasRelMinorPerturb (stepRelBound (25 * d) μ)
          (elemUpp2 n p acc.2.1 acc.2.2.1 acc.2.2.2 * rangeProdDesc kLo (kLo + d) acc.1.lowerFactor)
          (rangeProdDesc kLo (kLo + d) res.1.lowerFactor *
            elemUpp2 n p res.2.1 res.2.2.1 res.2.2.2)
  | 0, acc₀, acc, _, _, _, hu0_0, hv0_0, hu1_0, hB0, hps, hs1, hs2, hs3 =>
    ⟨fun _ _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, hB0, hu0_0, hv0_0, hu1_0, hps, hs1, hs2, hs3, by
      dsimp only [sweepLowerStepsFL]
      rw [Nat.mul_zero, Nat.add_zero, rangeProdDesc_of_le le_rfl, Matrix.mul_one, Matrix.one_mul]
      exact refl_step μ _⟩
  | d + 1, acc₀, acc, ρ, hρ, hdn, hu0_0, hv0_0, hu1_0, hB0, hps, hs1, hs2, hs3 => by
    have hstep := stepElemUpp2LowerFL_spec hμ0 hμ1 (hρ.sub 0) hp1 (by omega : 1 ≤ kLo + d)
      hu0_0 hv0_0 hu1_0 hB0 hps hs1 hs2 hs3
    set mid₀ := stepElemUpp2LowerFL p (kLo + d) acc₀.2 acc₀.1 RoundEnv.zero
    set mid := stepElemUpp2LowerFL p (kLo + d) acc.2 acc.1 (ρ.sub 0)
    obtain ⟨hm_Lf, hm_D, hm_U, hm0_nn, hmu0_0, hmv0_0, hmu1_0, hm_ps,
      hms1, hms2, hms3, hm_pert⟩ := hstep
    have hrec := sweepLowerStepsFL_spec hp1 hkLo hμ0 hμ1 d mid₀ mid (ρ.sub 1) (hρ.sub 1) (by omega)
      hmu0_0 hmv0_0 hmu1_0 hm0_nn hm_ps hms1 hms2 hms3
    set fin := sweepLowerStepsFL p kLo d mid (ρ.sub 1)
    obtain ⟨hr_Lf, hr_D, hr_U, hr0_nn, hru0_0, hrv0_0, hru1_0, hr_ps,
      hrs1, hrs2, hrs3, hr_pert⟩ := hrec
    dsimp only [sweepLowerStepsFL]; simp only [RoundEnv.sub_zero]
    refine ⟨fun k' hk1' _ ↦ (hr_Lf k' hk1' (by omega)).trans (hm_Lf k' hk1' (by omega)),
      hr_D.trans hm_D, fun l hl1 ↦ (hr_U l hl1).trans (hm_U l hl1),
      hr0_nn, hru0_0, hrv0_0, hru1_0, hr_ps, hrs1, hrs2, hrs3, ?_⟩
    have hm_nn := hm_ps.isNonneg hm0_nn
    have hrest : rangeProdDesc kLo (kLo + d) acc.1.lowerFactor =
        rangeProdDesc kLo (kLo + d) mid.1.lowerFactor :=
      rangeProdDesc_congr fun k _ _ ↦ (hm_Lf k (by omega) (by omega)).symm
    have htop : mid.1.lowerFactor (kLo + d) = fin.1.lowerFactor (kLo + d) :=
      (hr_Lf (kLo + d) (by omega) (Or.inr le_rfl)).symm
    have hcn_rest : (rangeProdDesc kLo (kLo + d) mid.1.lowerFactor).IsTotallyNonnegRect :=
      isTotallyNonnegRect_rangeProdDesc fun k _ _ ↦ lowerFactor_isTotallyNonnegRect hm_nn (by omega)
    have h1 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
      ((isTotallyNonnegRect_elemUpp2 n p (hs1.nonneg hu0_0) (hs2.nonneg hv0_0)
        (hs3.nonneg hu1_0)).mul (lowerFactor_isTotallyNonnegRect (hps.isNonneg hB0) (by omega)))
      hcn_rest hm_pert (refl_step μ (rangeProdDesc kLo (kLo + d) mid.1.lowerFactor))
    have h2 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
      (lowerFactor_isTotallyNonnegRect hm_nn (by omega))
      ((isTotallyNonnegRect_elemUpp2 n p (hms1.nonneg hmu0_0) (hms2.nonneg hmv0_0)
        (hms3.nonneg hmu1_0)).mul hcn_rest)
      (refl_step μ (mid.1.lowerFactor (kLo + d))) hr_pert
    rw [Nat.add_zero, Matrix.mul_assoc (mid.1.lowerFactor (kLo + d))] at h1
    rw [Nat.zero_add] at h2
    have h12 := h1.trans_stepRelBound hμ0 hμ1 h2
    rw [show 25 + 25 * d = 25 * (d + 1) by omega] at h12
    change HasRelMinorPerturb (stepRelBound (25 * (d + 1)) μ)
      (elemUpp2 n p acc.2.1 acc.2.2.1 acc.2.2.2 *
        rangeProdDesc kLo (kLo + d + 1) acc.1.lowerFactor)
      (rangeProdDesc kLo (kLo + d + 1) fin.1.lowerFactor *
        elemUpp2 n p fin.2.1 fin.2.2.1 fin.2.2.2)
    have hlhs :
        elemUpp2 n p acc.2.1 acc.2.2.1 acc.2.2.2 *
          rangeProdDesc kLo (kLo + d + 1) acc.1.lowerFactor =
        elemUpp2 n p acc.2.1 acc.2.2.1 acc.2.2.2 * acc.1.lowerFactor (kLo + d) *
          rangeProdDesc kLo (kLo + d) mid.1.lowerFactor := by
      rw [rangeProdDesc_succ_right (Nat.le_add_right kLo d), hrest, Matrix.mul_assoc]
    have hrhs :
        rangeProdDesc kLo (kLo + d + 1) fin.1.lowerFactor *
          elemUpp2 n p fin.2.1 fin.2.2.1 fin.2.2.2 =
        mid.1.lowerFactor (kLo + d) *
          (rangeProdDesc kLo (kLo + d) fin.1.lowerFactor *
            elemUpp2 n p fin.2.1 fin.2.2.1 fin.2.2.2) := by
      rw [rangeProdDesc_succ_right (Nat.le_add_right kLo d), ← htop, Matrix.mul_assoc]
    rw [hlhs, hrhs]; exact h12

lemma sweepLowerStepsFL_row_eq_of_lt {n m p kLo : ℕ} {i : Fin n} (hi : (i : ℕ) < p) (j : Fin m) :
    ∀ (d : ℕ) (acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) (ρ : RoundEnv),
      (sweepLowerStepsFL p kLo d acc ρ).1.gBar i j = acc.1.gBar i j ∧
        (sweepLowerStepsFL p kLo d acc ρ).1.g i j = acc.1.g i j
  | 0, _, _ => ⟨rfl, rfl⟩
  | d + 1, acc, ρ => by
    obtain ⟨h1, h2⟩ := sweepLowerStepsFL_row_eq_of_lt hi j d
      (stepElemUpp2LowerFL p (kLo + d) acc.2 acc.1 (ρ.sub 0)) (ρ.sub 1)
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · dsimp [stepElemUpp2LowerFL]; split_ifs <;> first | rfl | omega
    · dsimp [stepElemUpp2LowerFL]; split_ifs <;> first | rfl | omega

lemma sweepLowerStepsFL_firstCol_subdiag {n m p kLo : ℕ} (hkLo : 1 ≤ kLo) :
    ∀ (d : ℕ) (acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) (ρ : RoundEnv),
      (∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → 1 ≤ (r : ℕ) →
        acc.1.gBar r c = 1 ∧ acc.1.g r c = 0) →
      ∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → 1 ≤ (r : ℕ) →
        (sweepLowerStepsFL p kLo d acc ρ).1.gBar r c = 1 ∧
          (sweepLowerStepsFL p kLo d acc ρ).1.g r c = 0
  | 0, _, _, h, r, c, hc, hr => h r c hc hr
  | d + 1, acc, ρ, h, r, c, hc, hr => by
    refine sweepLowerStepsFL_firstCol_subdiag hkLo d _ (ρ.sub 1) (fun u v hv hu ↦ ?_) r c hc hr
    have hslot0 : ∀ q, q + 1 = kLo + d → lowerSlotOff acc.1 (kLo + d) q = 0 := fun q hqk ↦ by
      dsimp [lowerSlotOff]; split_ifs with hq
      · exact (h ⟨q + 1, hq.1⟩ ⟨q + 1 - (kLo + d), hq.2.1⟩ (by dsimp; omega) (by dsimp; omega)).2
      · rfl
    obtain ⟨_, _, hs0, hs1⟩ := calcStepLowerFL_unit_and_zero acc.2.1 acc.2.2.1 acc.2.2.2
      (lowerSlotBar acc.1 (kLo + d) p) (lowerSlotOff acc.1 (kLo + d) p)
      (lowerSlotBar acc.1 (kLo + d) (p + 1)) (lowerSlotOff acc.1 (kLo + d) (p + 1))
      ((ρ.sub 0).sub 0)
    dsimp [stepElemUpp2LowerFL]; refine ⟨?_, ?_⟩
    · split_ifs; exacts [(hs0 (hslot0 p (by omega))).1, (hs1 (hslot0 (p + 1) (by omega))).1,
        (h u v hv hu).1, (h u v hv hu).1]
    · split_ifs
      · rw [(h u v hv hu).2, flMul_def, mul_zero, zero_mul]
      · exact (hs0 (hslot0 p (by omega))).2
      · exact (hs1 (hslot0 (p + 1) (by omega))).2
      · exact (h u v hv hu).2
      · exact (h u v hv hu).2

lemma sweepLowerStepsFL_firstCol_gBar_eq_of_le {n m p kLo : ℕ} {i : Fin n} (hi : (i : ℕ) ≤ p)
    (j : Fin m) :
    ∀ (d : ℕ) (acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) (ρ : RoundEnv),
      (sweepLowerStepsFL p kLo d acc ρ).1.gBar i j = acc.1.gBar i j
  | 0, _, _ => rfl
  | d + 1, acc, ρ => by
    refine (sweepLowerStepsFL_firstCol_gBar_eq_of_le hi j d
      (stepElemUpp2LowerFL p (kLo + d) acc.2 acc.1 (ρ.sub 0)) (ρ.sub 1)).trans ?_
    dsimp [stepElemUpp2LowerFL]; split_ifs <;> first | rfl | omega

lemma sweepLowerStepsFL_zero_one_firstCol_tail {n m p kLo : ℕ} {μ : ℝ} (hμ1 : μ < 1) :
    ∀ (d : ℕ) (acc : BDRep n m ℝ × (ℝ × ℝ × ℝ)) (ρ : RoundEnv),
      ρ.BoundedBy μ → kLo ≤ p + 1 → kLo + d ≤ p + 3 →
      (∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 →
        (if kLo + d ≤ p + 1 then p + 1 else p + 2) ≤ (r : ℕ) → acc.1.gBar r c = 1) →
      (p + 2 ≤ kLo + d → acc.2.1 = 0 ∧ 0 < acc.2.2.1 ∧ 0 < acc.2.2.2) →
      ∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → p + 1 ≤ (r : ℕ) →
        (sweepLowerStepsFL p kLo d acc ρ).1.gBar r c = 1
  | 0, acc, _, _, hkLo, _, hacc, _, r, c, hc, hr =>
    hacc r c hc (by rw [ite_eq_left (by omega : kLo + 0 ≤ p + 1)]; exact hr)
  | d + 1, acc, ρ, hρ, hkLo, hle, hacc, hst, r, c, hc, hr => by
    set k := kLo + d
    have hρ0 := (hρ.sub 0).sub 0
    refine sweepLowerStepsFL_zero_one_firstCol_tail hμ1 d
      (stepElemUpp2LowerFL p k acc.2 acc.1 (ρ.sub 0)) (ρ.sub 1) (hρ.sub 1) hkLo (by omega)
      (fun u v hv hu ↦ ?_) (fun hk2 ↦ ?_) r c hc hr
    · dsimp [stepElemUpp2LowerFL]
      by_cases hband : (u : ℕ) = (v : ℕ) + k
      · rw [ite_eq_left hband]
        by_cases hu1 : (u : ℕ) = p + 1
        · rw [ite_eq_left hu1]
          obtain ⟨hu0, hv0, _⟩ := hst (by omega)
          dsimp [calcStepLowerFL, mkStepLower]
          rw [hu0, flMul_def, zero_mul, zero_mul, flAdd_def, zero_add]
          by_cases hx0 : lowerSlotOff acc.1 k p = 0
          · rw [hx0, flMul_def, mul_zero, zero_mul, zero_mul, ite_eq_right (by norm_num),
              ite_eq_left rfl]
          · have hp1 : flMul acc.2.2.1 (lowerSlotOff acc.1 k p) (hρ0.apply 1 |> fun _ ↦
                ((ρ.sub 0).sub 0).pert 1) ≠ 0 :=
              mt (flMul_eq_zero_iff (hρ0.apply 1) hμ1).mp (not_or.mpr ⟨hv0.ne', hx0⟩)
            have hw0 : flMul acc.2.2.1 (lowerSlotOff acc.1 k p) (((ρ.sub 0).sub 0).pert 1) *
                (1 + ((ρ.sub 0).sub 0).pert 2) ≠ 0 := by
              have h12 : 0 < 1 + ((ρ.sub 0).sub 0).pert 2 := by
                linarith [neg_le_abs (((ρ.sub 0).sub 0).pert 2), hρ0.apply 2]
              exact mul_ne_zero hp1 h12.ne'
            rw [ite_eq_left hw0]
        · rw [ite_eq_right hu1]
          by_cases hu2 : (u : ℕ) = p + 2
          · rw [ite_eq_left hu2]
            have hkp2 : k = p + 2 := by omega
            obtain ⟨hu0, _, hu1_pos⟩ := hst (by omega)
            have hxb1 : lowerSlotBar acc.1 k (p + 1) = 1 := by
              dsimp [lowerSlotBar]; split_ifs with hp
              · exact hacc ⟨p + 1 + 1, hp.1⟩ ⟨p + 1 + 1 - k, hp.2.1⟩
                  (by dsimp; omega) (by dsimp; split_ifs <;> omega)
              · rfl
            have hl_off : lowerSlotOff acc.1 k p = 0 := by
              dsimp [lowerSlotOff]; rw [dite_eq_right (by omega)]
            have hux1 : 0 < flMul acc.2.2.2 1 (((ρ.sub 0).sub 0).pert 3) :=
              flMul_pos hu1_pos zero_lt_one (hρ0.apply 3) hμ1
            dsimp [calcStepLowerFL, mkStepLower]
            rw [hu0, hxb1, hl_off, flMul_def, zero_mul, zero_mul, flMul_def, mul_zero, zero_mul,
              flAdd_def, add_zero, zero_mul]
            simp only [not_true_eq_false, not_false_eq_true, ↓reduceIte, hux1.ne']
          · rw [ite_eq_right hu2]; exact hacc u v hv (by split_ifs at hu ⊢ <;> omega)
      · rw [ite_eq_right hband]; exact hacc u v hv (by split_ifs at hu ⊢ <;> omega)
    · have hkp2 : k = p + 2 := by omega
      obtain ⟨hu0, hv0, hu1_pos⟩ := hst (by omega)
      have hxb1 : lowerSlotBar acc.1 k (p + 1) = 1 := by
        dsimp [lowerSlotBar]; split_ifs with hp
        · exact hacc ⟨p + 1 + 1, hp.1⟩ ⟨p + 1 + 1 - k, hp.2.1⟩
            (by dsimp; omega) (by dsimp; split_ifs <;> omega)
        · rfl
      have hl_off : lowerSlotOff acc.1 k p = 0 := by
        dsimp [lowerSlotOff]; rw [dite_eq_right (by omega)]
      have hux1 : 0 < flMul acc.2.2.2 1 (((ρ.sub 0).sub 0).pert 3) :=
        flMul_pos hu1_pos zero_lt_one (hρ0.apply 3) hμ1
      have hv1 : 0 < flMul acc.2.2.1 1 (((ρ.sub 0).sub 0).pert 7) :=
        flMul_pos hv0 zero_lt_one (hρ0.apply 7) hμ1
      dsimp [stepElemUpp2LowerFL, calcStepLowerFL, mkStepLower]
      rw [hu0, hxb1, hl_off, flMul_def, zero_mul, zero_mul, flMul_def, mul_zero, zero_mul,
        flAdd_def, add_zero, zero_mul]
      simp only [not_true_eq_false, not_false_eq_true, ↓reduceIte, hux1.ne']
      exact ⟨trivial, hv1, hux1⟩

end ElemUpdatesFL
end
end Papers.arxiv_2510_10502
