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

public import Papers.arxiv_2510_10502.RangeUpdatesFL

import Mathlib.Tactic.Linarith

/-!
# Floating-Point Row/Column Deletion and Algorithm 1 Extraction

This module formalizes floating-point single and multiple row/column deletion (`deleteRowBDFL`,
`deleteColBDFL`, `deleteRowsBDFL`, `deleteColsBDFL`) and Algorithm 1 condensed submatrix extraction
(`extractSubmatrixBDFL`) on `BDRep n m ℝ` for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.deleteRowBDFL`, `Papers.arxiv_2510_10502.deleteColBDFL`:
  floating-point single-row and single-column deletions preserving unit-normalization, positive
  scaling, reduced first-column/first-row entries, and $O(n m \mu)$ minor accuracy.
* `Papers.arxiv_2510_10502.deleteRowsBDFL`, `Papers.arxiv_2510_10502.deleteColsBDFL`,
  `Papers.arxiv_2510_10502.extractSubmatrixBDFL`: floating-point Algorithm 1 submatrix
  extraction preserving unit-normalization, positive scaling, and $O(k n m \mu)$ minor accuracy.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{a1}`, lines 461–497) and Section 4.3 (`\label{er2}`,
  lines 853, 868–878).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

noncomputable section

private def idOrderEmb (n : ℕ) : Fin n ↪o Fin n :=
  OrderEmbedding.ofStrictMono id fun _ _ h ↦ h

private lemma hasRelMinorPerturb_deleteRow {n m : ℕ} {ε : ℝ} (r : Fin n)
    {A Â : Matrix (Fin n) (Fin m) ℝ} (h : HasRelMinorPerturb ε A Â) :
    HasRelMinorPerturb ε (deleteRow r A) (deleteRow r Â) :=
  h.submatrix (complOrderEmb (singleOrderEmb r)) (idOrderEmb m)

private lemma hasRelMinorPerturb_deleteCol {n m : ℕ} {ε : ℝ} (c : Fin m)
    {A Â : Matrix (Fin n) (Fin m) ℝ} (h : HasRelMinorPerturb ε A Â) :
    HasRelMinorPerturb ε (deleteCol c A) (deleteCol c Â) :=
  h.submatrix (idOrderEmb n) (complOrderEmb (singleOrderEmb c))

private lemma hasRelMinorPerturb_deleteRows {k n m : ℕ} {ε : ℝ} (α : Fin k ↪o Fin n)
    {A Â : Matrix (Fin n) (Fin m) ℝ} (h : HasRelMinorPerturb ε A Â) :
    HasRelMinorPerturb ε (deleteRows α A) (deleteRows α Â) :=
  h.submatrix (complOrderEmb α) (idOrderEmb m)

private lemma hasRelMinorPerturb_deleteCols {l n m : ℕ} {ε : ℝ} (β : Fin l ↪o Fin m)
    {A Â : Matrix (Fin n) (Fin m) ℝ} (h : HasRelMinorPerturb ε A Â) :
    HasRelMinorPerturb ε (deleteCols β A) (deleteCols β Â) :=
  h.submatrix (idOrderEmb n) (complOrderEmb β)

/-! ### 1. Single and multiple row/column deletion and Algorithm 1 FL -/

section ExtractionFL

/-- Floating-point single-row deletion on `BDRep n m ℝ`. -/
def deleteRowBDFL {n m : ℕ} (r : Fin n) (B : BDRep n m ℝ) (ρ : RoundEnv) : BDRep (n - 1) m ℝ :=
  (leftMulBiuppBDFL (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1) B (ρ.sub 0)).takeRowsFL (n - 1)
    (Nat.sub_le n 1) (ρ.sub 1)

theorem deleteRowBDFL_isUnitNormalized {n m : ℕ} (r : Fin n) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (deleteRowBDFL r B ρ).IsUnitNormalized := by
  have hu := leftMulBiuppBDFL_isUnitNormalized (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1) hB (ρ.sub 0)
  rw [deleteRowBDFL, BDRep.takeRowsFL_eq_takeRows hu]
  exact BDRep.takeRows_isUnitNormalized (n - 1) (Nat.sub_le n 1) hu

theorem deleteRowBDFL_spec {n m : ℕ} (r : Fin n) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {B₀ B : BDRep n m ℝ}
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := deleteRowBDFL r B₀ RoundEnv.zero
    let res := deleteRowBDFL r B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = deleteRow r B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (60 * (n - 1) * (m + 1)) μ)
        (deleteRow r B.eval) res.eval := by
  have hB : B.IsNonneg := hpsB.isNonneg hB₀
  have hB_u : B.IsUnitNormalized := hpsB.sameSign.isUnitNormalized hB₀_u
  obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, hm_pert⟩ := leftMulBiuppBDFL_spec (r : ℕ) (n - 1)
    hμ0 hμ1 (hρ.sub 0) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ zero_le_one) hB₀ hB₀_u
    (fun _ _ _ ↦ .refl 0) (fun _ _ _ ↦ .refl 1) hpsB
  have hm_u :
      (leftMulBiuppBDFL (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1) B (ρ.sub 0)).IsUnitNormalized :=
    leftMulBiuppBDFL_isUnitNormalized _ _ _ _ hB_u (ρ.sub 0)
  dsimp only [deleteRowBDFL]; rw [RoundEnv.sub_zero, RoundEnv.sub_zero,
    BDRep.takeRowsFL_eq_takeRows hm0_u, BDRep.takeRowsFL_eq_takeRows hm_u]
  have hps_res := takeRows_posScaled (n - 1) (Nat.sub_le n 1) hm_ps
  refine ⟨BDRep.takeRows_isNonneg _ (Nat.sub_le n 1) hm0_nn,
    BDRep.takeRows_isUnitNormalized _ (Nat.sub_le n 1) hm0_u, ?_, hps_res,
    hps_res.isNonneg (BDRep.takeRows_isNonneg _ (Nat.sub_le n 1) hm0_nn), ?_⟩
  · rw [BDRep.takeRows_eval, hm0_ev, ← Matrix.mul_assoc]; exact rectRowDel_mul r B₀.eval
  · have hrect : rectRowDel n r ℝ =
        rectId (n - 1) n ℝ * biupp n (r : ℕ) (n - 1) (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl
    rw [BDRep.takeRows_eval, ← rectRowDel_mul r B.eval, hrect, Matrix.mul_assoc]
    have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
      (isTotallyNonnegRect_rectId (n - 1) n)
      ((isTotallyNonnegRect_biupp n (r : ℕ) (n - 1) (fun _ _ _ ↦ le_rfl)
        (fun _ _ _ ↦ zero_le_one)).mul (B.isTotallyNonnegRect hB))
      (refl_step μ (rectId (n - 1) n ℝ)) hm_pert
    rw [Nat.zero_add] at hmul
    refine hmul.mono (stepRelBound_mono_left ?_ hμ0 hμ1)
    have hle : min (n - 1) n - (r : ℕ) ≤ n - 1 := by omega
    calc (min (n - 1) n - (r : ℕ)) * (60 * (m + 1))
        ≤ (n - 1) * (60 * (m + 1)) := Nat.mul_le_mul_right _ hle
      _ = 60 * (n - 1) * (m + 1) := by ring

theorem deleteRowBDFL_firstCol_subdiag {n m : ℕ} (r : Fin n) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv)
    (hcol : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin (n - 1)) (j : Fin m) (hj : (j : ℕ) = 0) (hi : 1 ≤ (i : ℕ)) :
    (deleteRowBDFL r B ρ).gBar i j = 1 ∧ (deleteRowBDFL r B ρ).g i j = 0 := by
  have hu := leftMulBiuppBDFL_isUnitNormalized (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1) hB (ρ.sub 0)
  rw [deleteRowBDFL, BDRep.takeRowsFL_eq_takeRows hu]
  obtain ⟨h1, h2⟩ := leftMulBiuppBDFL_firstCol_subdiag (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (ρ.sub 0) hcol ⟨(i : ℕ), Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ j hj hi
  simp only [BDRep.takeRows_gBar_apply, BDRep.takeRows_g_apply]
  refine ⟨h1, ?_⟩
  split_ifs <;> simp [h2]

theorem deleteRowBDFL_firstCol_tail {n m : ℕ} (r : Fin n) {μ : ℝ} {ρ : RoundEnv}
    (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {B : BDRep n m ℝ} (hB : B.IsUnitNormalized)
    (htail : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → (r : ℕ) + 2 ≤ (i : ℕ) → B.gBar i j = 1)
    (i : Fin (n - 1)) (j : Fin m) (hj : (j : ℕ) = 0) (hi : (r : ℕ) + 1 ≤ (i : ℕ)) :
    (deleteRowBDFL r B ρ).gBar i j = 1 := by
  have hu := leftMulBiuppBDFL_isUnitNormalized (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1) hB (ρ.sub 0)
  rw [deleteRowBDFL, BDRep.takeRowsFL_eq_takeRows hu, BDRep.takeRows_gBar_apply]
  exact leftMulBiuppBDFL_zero_one_firstCol_tail (r : ℕ) (n - 1) hμ1 (hρ.sub 0)
    (by have := i.2; omega) htail ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ j hj hi

/-- Floating-point single-column deletion on `BDRep n m ℝ` via transpose duality. -/
def deleteColBDFL {n m : ℕ} (c : Fin m) (B : BDRep n m ℝ) (ρ : RoundEnv) : BDRep n (m - 1) ℝ :=
  (deleteRowBDFL c B.transpose ρ).transpose

theorem deleteColBDFL_isUnitNormalized {n m : ℕ} (c : Fin m) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (deleteColBDFL c B ρ).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (deleteRowBDFL_isUnitNormalized c (BDRep.isUnitNormalized_transpose_iff.mpr hB) ρ)

theorem deleteColBDFL_spec {n m : ℕ} (c : Fin m) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {B₀ B : BDRep n m ℝ}
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := deleteColBDFL c B₀ RoundEnv.zero
    let res := deleteColBDFL c B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = deleteCol c B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (60 * (m - 1) * (n + 1)) μ)
        (deleteCol c B.eval) res.eval := by
  obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ := deleteRowBDFL_spec c hμ0 hμ1 hρ
    (BDRep.isNonneg_transpose_iff.mpr hB₀) (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u)
    hpsB.transpose
  refine ⟨BDRep.isNonneg_transpose_iff.mpr h0_nn,
    BDRep.isUnitNormalized_transpose_iff.mpr h0_u, ?_, h_ps.transpose,
    BDRep.isNonneg_transpose_iff.mpr h_nn, ?_⟩
  · rw [deleteColBDFL, BDRep.transpose_eval, h0_ev, BDRep.transpose_eval, transpose_deleteRow,
      Matrix.transpose_transpose]
  · rw [← hasRelMinorPerturb_transpose_iff, deleteColBDFL, BDRep.transpose_eval,
      transpose_deleteCol, ← BDRep.transpose_eval]
    exact h_pert

theorem deleteColBDFL_firstCol_subdiag {n m : ℕ} {c : Fin m} (hc : 1 ≤ (c : ℕ))
    {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv)
    (hcol : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin n) (j : Fin (m - 1)) (hj : (j : ℕ) = 0) (hi : 1 ≤ (i : ℕ)) :
    (deleteColBDFL c B ρ).gBar i j = 1 ∧ (deleteColBDFL c B ρ).g i j = 0 := by
  have hlt : (⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 (Nat.sub_le m 1)⟩ : Fin m).val < (c : ℕ) := by
    dsimp; omega
  obtain ⟨h1, h2⟩ := leftMulBiuppBDFL_row_eq_of_lt (c : ℕ) (m - 1) (fun _ ↦ 0) (fun _ ↦ 1)
    B.transpose (ρ.sub 0) hlt i
  obtain ⟨hb0, hg0⟩ := hcol i ⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 (Nat.sub_le m 1)⟩ hj hi
  rw [BDRep.transpose_gBar, Matrix.transpose_apply] at h1
  rw [BDRep.transpose_g, Matrix.transpose_apply] at h2
  have hu := leftMulBiuppBDFL_isUnitNormalized (c : ℕ) (m - 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (BDRep.isUnitNormalized_transpose_iff.mpr hB) (ρ.sub 0)
  dsimp only [deleteColBDFL, deleteRowBDFL]
  rw [BDRep.takeRowsFL_eq_takeRows hu]
  simp only [BDRep.transpose_gBar, BDRep.transpose_g, Matrix.transpose_apply,
    BDRep.takeRows_gBar_apply, BDRep.takeRows_g_apply]
  refine ⟨h1.trans hb0, ?_⟩
  split_ifs <;> simp [h2.trans hg0]

theorem deleteColBDFL_firstRow_tail {n m : ℕ} (c : Fin m) {μ : ℝ} {ρ : RoundEnv}
    (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {B : BDRep n m ℝ} (hB : B.IsUnitNormalized)
    (htail : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = 0 → (c : ℕ) + 2 ≤ (j : ℕ) → B.gBar i j = 1)
    (i : Fin n) (j : Fin (m - 1)) (hi : (i : ℕ) = 0) (hj : (c : ℕ) + 1 ≤ (j : ℕ)) :
    (deleteColBDFL c B ρ).gBar i j = 1 :=
  deleteRowBDFL_firstCol_tail c hμ1 hρ (BDRep.isUnitNormalized_transpose_iff.mpr hB)
    (fun a b ha hb ↦ htail b a ha hb) j i hi hj

/-- Floating-point sequential deletion of rows `α : Fin k ↪o Fin n` from `B : BDRep n m ℝ`. -/
def deleteRowsBDFL {m : ℕ} :
    ∀ {k n : ℕ} (_α : Fin k ↪o Fin n), BDRep n m ℝ → RoundEnv → BDRep (n - k) m ℝ
  | 0, _, _, B, _ => B
  | k + 1, n, α, B, ρ =>
    (deleteRowsBDFL (initOrderEmb α)
      (deleteRowBDFL (α (Fin.last k)) B (ρ.sub 0)) (ρ.sub 1)).castDim (by omega) rfl

theorem deleteRowsBDFL_isUnitNormalized {m : ℕ} :
    ∀ {k n : ℕ} (α : Fin k ↪o Fin n) {B : BDRep n m ℝ}, B.IsUnitNormalized → ∀ ρ,
      (deleteRowsBDFL α B ρ).IsUnitNormalized
  | 0, _, _, _, hB, _ => hB
  | k + 1, _, α, _, hB, ρ =>
    BDRep.castDim_isUnitNormalized (by omega) rfl
      (deleteRowsBDFL_isUnitNormalized (initOrderEmb α)
        (deleteRowBDFL_isUnitNormalized (α (Fin.last k)) hB (ρ.sub 0)) (ρ.sub 1))

private def finCastOrderEmbFL {n m : ℕ} (h : n = m) : Fin n ↪o Fin m :=
  OrderEmbedding.ofStrictMono (Fin.cast h) fun _ _ hij ↦ hij

theorem deleteRowsBDFL_spec {m : ℕ} :
    ∀ {k n : ℕ} (α : Fin k ↪o Fin n) {μ : ℝ} {ρ : RoundEnv},
      0 ≤ μ → μ < 1 → ρ.BoundedBy μ → ∀ {B₀ B : BDRep n m ℝ},
      B₀.IsNonneg → B₀.IsUnitNormalized → BDRep.PosScaled B₀ B →
      let res₀ := deleteRowsBDFL α B₀ RoundEnv.zero
      let res := deleteRowsBDFL α B ρ
      res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = deleteRows α B₀.eval ∧
        BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
        HasRelMinorPerturb (stepRelBound (60 * k * (n - 1) * (m + 1)) μ)
          (deleteRows α B.eval) res.eval
  | 0, _, α, μ, _, hμ0, hμ1, _, _, B, hB₀, hB₀_u, hpsB => by
    refine ⟨hB₀, hB₀_u, by rw [deleteRowsBDFL, deleteRows_zero], hpsB, hpsB.isNonneg hB₀, ?_⟩
    rw [deleteRowsBDFL, deleteRows_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]
    exact refl_step μ B.eval
  | k + 1, n, α, μ, ρ, hμ0, hμ1, hρ, B₀, B, hB₀, hB₀_u, hpsB => by
    obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, hm_pert⟩ :=
      deleteRowBDFL_spec (α (Fin.last k)) hμ0 hμ1 (hρ.sub 0) hB₀ hB₀_u hpsB
    obtain ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, hr_nn, hr_pert⟩ :=
      deleteRowsBDFL_spec (initOrderEmb α) hμ0 hμ1 (hρ.sub 1) hm0_nn hm0_u hm_ps
    dsimp only [deleteRowsBDFL]; rw [RoundEnv.sub_zero, RoundEnv.sub_zero]
    refine ⟨BDRep.castDim_isNonneg (by omega) rfl hr0_nn,
      BDRep.castDim_isUnitNormalized (by omega) rfl hr0_u, ?_,
      hr_ps.castDim (by omega) rfl, BDRep.castDim_isNonneg (by omega) rfl hr_nn, ?_⟩
    · rw [BDRep.castDim_eval, hr0_ev, hm0_ev, deleteRows_succ_eq α B₀.eval]; rfl
    · have hm_sub := hasRelMinorPerturb_deleteRows (initOrderEmb α) hm_pert
      have htot := (hm_sub.trans_stepRelBound hμ0 hμ1 hr_pert).submatrix
        (finCastOrderEmbFL (by omega : n - (k + 1) = (n - 1) - k)) (idOrderEmb m)
      rw [BDRep.castDim_eval, deleteRows_succ_eq α B.eval]
      refine htot.mono (stepRelBound_mono_left ?_ hμ0 hμ1)
      have hn1 : n - 1 - 1 ≤ n - 1 := Nat.sub_le (n - 1) 1
      calc 60 * (n - 1) * (m + 1) + 60 * k * (n - 1 - 1) * (m + 1)
          ≤ 60 * (n - 1) * (m + 1) + 60 * k * (n - 1) * (m + 1) := by gcongr
        _ = 60 * (k + 1) * (n - 1) * (m + 1) := by ring

/-- Floating-point sequential deletion of columns `β : Fin l ↪o Fin m` from `B : BDRep n m ℝ`. -/
def deleteColsBDFL {l n m : ℕ} (β : Fin l ↪o Fin m) (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n (m - l) ℝ :=
  (deleteRowsBDFL β B.transpose ρ).transpose

theorem deleteColsBDFL_isUnitNormalized {l n m : ℕ} (β : Fin l ↪o Fin m) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (deleteColsBDFL β B ρ).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (deleteRowsBDFL_isUnitNormalized β (BDRep.isUnitNormalized_transpose_iff.mpr hB) ρ)

theorem deleteColsBDFL_spec {l n m : ℕ} (β : Fin l ↪o Fin m) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) {B₀ B : BDRep n m ℝ}
    (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized) (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := deleteColsBDFL β B₀ RoundEnv.zero
    let res := deleteColsBDFL β B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = deleteCols β B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (60 * l * (m - 1) * (n + 1)) μ)
        (deleteCols β B.eval) res.eval := by
  obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ := deleteRowsBDFL_spec β hμ0 hμ1 hρ
    (BDRep.isNonneg_transpose_iff.mpr hB₀) (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u)
    hpsB.transpose
  refine ⟨BDRep.isNonneg_transpose_iff.mpr h0_nn,
    BDRep.isUnitNormalized_transpose_iff.mpr h0_u, ?_, h_ps.transpose,
    BDRep.isNonneg_transpose_iff.mpr h_nn, ?_⟩
  · rw [deleteColsBDFL, BDRep.transpose_eval, h0_ev, BDRep.transpose_eval, transpose_deleteRows,
      Matrix.transpose_transpose]
  · rw [← hasRelMinorPerturb_transpose_iff, deleteColsBDFL, BDRep.transpose_eval,
      transpose_deleteCols, ← BDRep.transpose_eval]
    exact h_pert

/-- Floating-point Algorithm 1 condensed submatrix extraction on `BDRep n m ℝ`. -/
def extractSubmatrixBDFL {k l n m : ℕ} (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m)
    (B : BDRep n m ℝ) (ρ : RoundEnv) : BDRep (n - k) (m - l) ℝ :=
  deleteColsBDFL β (deleteRowsBDFL α B (ρ.sub 0)) (ρ.sub 1)

theorem extractSubmatrixBDFL_isUnitNormalized {k l n m : ℕ} (α : Fin k ↪o Fin n)
    (β : Fin l ↪o Fin m) {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (extractSubmatrixBDFL α β B ρ).IsUnitNormalized :=
  deleteColsBDFL_isUnitNormalized β
    (deleteRowsBDFL_isUnitNormalized α hB (ρ.sub 0)) (ρ.sub 1)

/-- Full floating-point specification of Algorithm 1 (`extractSubmatrixBDFL`). -/
theorem extractSubmatrixBDFL_spec {k l n m : ℕ} (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m)
    {μ : ℝ} {ρ : RoundEnv} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {B₀ B : BDRep n m ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsB : BDRep.PosScaled B₀ B) :
    let res₀ := extractSubmatrixBDFL α β B₀ RoundEnv.zero
    let res := extractSubmatrixBDFL α β B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = deleteSubmatrix α β B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb
        (stepRelBound (60 * k * (n - 1) * (m + 1) + 60 * l * (m - 1) * (n - k + 1)) μ)
        (deleteSubmatrix α β B.eval) res.eval := by
  obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, hm_pert⟩ :=
    deleteRowsBDFL_spec α hμ0 hμ1 (hρ.sub 0) hB₀ hB₀_u hpsB
  obtain ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, hr_nn, hr_pert⟩ :=
    deleteColsBDFL_spec β hμ0 hμ1 (hρ.sub 1) hm0_nn hm0_u hm_ps
  dsimp only [extractSubmatrixBDFL]; rw [RoundEnv.sub_zero, RoundEnv.sub_zero]
  refine ⟨hr0_nn, hr0_u, ?_, hr_ps, hr_nn, ?_⟩
  · rw [hr0_ev, hm0_ev, deleteSubmatrix_eq_deleteCols_deleteRows]
  · rw [deleteSubmatrix_eq_deleteCols_deleteRows]
    exact (hasRelMinorPerturb_deleteCols β hm_pert).trans_stepRelBound hμ0 hμ1 hr_pert

end ExtractionFL

end
end Papers.arxiv_2510_10502
