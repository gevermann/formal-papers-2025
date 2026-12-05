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

public import Papers.arxiv_2510_10502.OrthogElimFL
public import Papers.arxiv_2510_10502.ZeroScansBD

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floating-Point Zero-Row and Zero-Column Deletion Scans on Condensed Representations

Floating-point counterparts of all four recursive zero-row/zero-column deletion scans
(`deleteZeroRowsFromFirstColBDFL`, `deleteZeroColsFromFirstRowBDFL`,
`deleteZeroInnerRowsColBDFL`, `deleteZeroInnerColsRowBD2FL`) on `BDRep n' m' ℝ`, with exact
`RoundEnv.zero` positive-scaling invariants, compound-minor bounds, and `SVRelApprox` stage
singular-value and rank guarantees for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`),
under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2510_10502.deleteZeroRowsFromFirstColBDFL`, `_twoFactor_spec`, `_stage_sv`
* `Papers.arxiv_2510_10502.deleteZeroColsFromFirstRowBDFL`, `_twoFactor_spec`, `_stage_sv`
* `Papers.arxiv_2510_10502.deleteZeroInnerRowsColBDFL`, `_spec`, `_stage_sv`
* `Papers.arxiv_2510_10502.deleteZeroInnerColsRowBD2FL`, `_spec`, `_stage_sv`

## Source correspondence
* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.1
  (lines 540–633), Section 4.2 (lines 677–828), and Section 4.3 (lines 853, 868–878).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

noncomputable section

/-! ### 1. Structural, Cost, and Stage-SV Helpers -/

section Helpers

/-- Deleting any row `r : Fin n` preserves `HasZeroFirstColSubdiag` in floating point. -/
theorem deleteRowBDFL_hasZeroFirstColSubdiag {n m : ℕ} (r : Fin n) {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) (hcol : B.HasZeroFirstColSubdiag) :
    (deleteRowBDFL r B ρ).HasZeroFirstColSubdiag :=
  (BDRep.hasZeroFirstColSubdiag_def _).mpr fun i j hj hi ↦
    deleteRowBDFL_firstCol_subdiag r hB ρ ((BDRep.hasZeroFirstColSubdiag_def B).mp hcol) i j hj hi

/-- Deleting any column `c : Fin m` with `1 ≤ c` preserves `HasZeroFirstColSubdiag` in
floating point. -/
theorem deleteColBDFL_hasZeroFirstColSubdiag {n m : ℕ} {c : Fin m} (hc : 1 ≤ (c : ℕ))
    {B : BDRep n m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) (hcol : B.HasZeroFirstColSubdiag) :
    (deleteColBDFL c B ρ).HasZeroFirstColSubdiag :=
  (BDRep.hasZeroFirstColSubdiag_def _).mpr fun i j hj hi ↦ deleteColBDFL_firstCol_subdiag hc hB ρ
    ((BDRep.hasZeroFirstColSubdiag_def B).mp hcol) i j hj hi

private lemma scan_cost_le (a b c : ℕ) (ha : 0 < a) (hb : b ≤ a - 1) :
    60 * (a - 1) * c + 60 * (a - 1 - b) * (a - 1) * c ≤ 60 * (a - b) * a * c := by
  have hsub : a - b = 1 + (a - 1 - b) := by omega
  calc 60 * (a - 1) * c + 60 * (a - 1 - b) * (a - 1) * c
      = 60 * (1 + (a - 1 - b)) * (a - 1) * c := by ring
    _ = 60 * (a - b) * (a - 1) * c := by rw [hsub]
    _ ≤ 60 * (a - b) * a * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le a 1))

private lemma two_mul_cast_lt_one_of_add {N₁ N₂ N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hsum : N₁ + N₂ ≤ N) (h2Nμ : 2 * (N : ℝ) * μ < 1) :
    2 * (N₁ : ℝ) * μ < 1 ∧ 2 * (N₂ : ℝ) * μ < 1 ∧ 2 * ((N₁ + N₂ : ℕ) : ℝ) * μ < 1 := by
  have h1 : (N₁ : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_trans (Nat.le_add_right _ _) hsum)
  have h2 : (N₂ : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_trans (Nat.le_add_left _ _) hsum)
  have hs : ((N₁ + N₂ : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hsum
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma hasUnitFirstColBar_of_tail {n m : ℕ} {B : BDRep n m ℝ} {k : ℕ} (hk : k ≤ 1)
    (htail : ∀ i : Fin n, k ≤ (i : ℕ) → ∀ hm : 0 < m, B.gBar i ⟨0, hm⟩ = 1) :
    B.HasUnitFirstColBar :=
  (BDRep.hasUnitFirstColBar_def B).mpr fun i j hj hi ↦ by
    have hm : 0 < m := hj ▸ j.2; rw [show j = ⟨0, hm⟩ from Fin.ext hj]
    exact htail i (le_trans hk hi) hm

private lemma hasUnitFirstRowBarFrom_of_tail {n m : ℕ} {B : BDRep n m ℝ} {k : ℕ} (hk : k ≤ 2)
    (htail : ∀ j : Fin m, k ≤ (j : ℕ) → ∀ hn : 0 < n, B.gBar ⟨0, hn⟩ j = 1) :
    B.HasUnitFirstRowBarFrom 2 :=
  (BDRep.hasUnitFirstRowBarFrom_def 2 B).mpr fun i j hi hj ↦ by
    have hn : 0 < n := hi ▸ i.2; rw [show i = ⟨0, hn⟩ from Fin.ext hi]
    exact htail j (le_trans hk hj) hn

private lemma tail_step_row {n m k : ℕ} {B : BDRep n m ℝ} (hm : 0 < m) (hk : k + 1 < n)
    (hB_u : B.IsUnitNormalized) (h0 : B.gBar ⟨k + 1, hk⟩ ⟨0, hm⟩ ≠ 0)
    (htail : ∀ i : Fin n, k + 2 ≤ (i : ℕ) → ∀ hm' : 0 < m, B.gBar i ⟨0, hm'⟩ = 1) :
    ∀ i : Fin n, k + 1 ≤ (i : ℕ) → ∀ hm' : 0 < m, B.gBar i ⟨0, hm'⟩ = 1 := fun i hik hm' ↦ by
  rcases eq_or_lt_of_le hik with heq | hgt
  · rw [show i = ⟨k + 1, hk⟩ from Fin.ext heq.symm, show (⟨0, hm'⟩ : Fin m) = ⟨0, hm⟩ from rfl]
    exact (hB_u ⟨k + 1, hk⟩ ⟨0, hm⟩ (by dsimp; omega)).resolve_left h0
  · exact htail i hgt hm'

private lemma tail_step_col {n m k : ℕ} {B : BDRep n m ℝ} (hn : 0 < n) (hk : k + 2 < m)
    (hB_u : B.IsUnitNormalized) (h0 : B.gBar ⟨0, hn⟩ ⟨k + 2, hk⟩ ≠ 0)
    (htail : ∀ j : Fin m, k + 3 ≤ (j : ℕ) → ∀ hn' : 0 < n, B.gBar ⟨0, hn'⟩ j = 1) :
    ∀ j : Fin m, k + 2 ≤ (j : ℕ) → ∀ hn' : 0 < n, B.gBar ⟨0, hn'⟩ j = 1 := fun j hjk hn' ↦ by
  rcases eq_or_lt_of_le hjk with heq | hgt
  · rw [show j = ⟨k + 2, hk⟩ from Fin.ext heq.symm, show (⟨0, hn'⟩ : Fin n) = ⟨0, hn⟩ from rfl]
    exact (hB_u ⟨0, hn⟩ ⟨k + 2, hk⟩ (by dsimp; omega)).resolve_left h0
  · exact htail j hgt hn'

private lemma isTotallyNonnegRect_deleteRow {n m : ℕ} (r : Fin n) {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.IsTotallyNonnegRect) : (deleteRow r A).IsTotallyNonnegRect :=
  hA.submatrix (complOrderEmb (singleOrderEmb r)).strictMono strictMono_id

private lemma isTotallyNonnegRect_deleteCol {n m : ℕ} (c : Fin m) {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.IsTotallyNonnegRect) : (deleteCol c A).IsTotallyNonnegRect :=
  hA.submatrix strictMono_id (complOrderEmb (singleOrderEmb c)).strictMono

private lemma outerRow_del_sv_rank {n₀ n_K t n' r' m' N_step : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (h2Nμ : 2 * (N_step : ℝ) * μ < 1) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ q, 0 ≤ d q) (he : ∀ q, 0 ≤ e q) (p : Fin n')
    (hp1 : (p : ℕ) + 1 < n') (hr : 0 < r') {B : BDRep n' r' ℝ} (hB_nn : B.IsNonneg)
    (h0 : B.gBar ⟨(p : ℕ) + 1, hp1⟩ ⟨0, hr⟩ = 0) {B' : BDRep (n' - 1) r' ℝ}
    {R_trail : Matrix (Fin r') (Fin m') ℝ} (hR_cn : R_trail.IsTotallyNonnegRect)
    (hpert : HasRelMinorPerturb (stepRelBound N_step μ) (deleteRow p B.eval) B'.eval) :
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (B.eval * R_trail)
    let M_out := deflateStageMatrix n₀ n_K t (n' - 1) m' (by omega) htm d e (B'.eval * R_trail)
    M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N_step μ
      ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  have hrow0 : ∀ c : Fin m', (B.eval * R_trail) p c = 0 := fun c ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [show p = ⟨(⟨(p : ℕ) + 1, hp1⟩ : Fin n').val - 1, by omega⟩ from Fin.ext rfl,
      B.eval_row_eq_zero_of_gBar_firstCol_eq_zero (by dsimp; omega) (fun _ ↦ h0) s, zero_mul]
  have hdel_eq : deleteRow p B.eval * R_trail = deleteRow p (B.eval * R_trail) := by
    rw [← rectRowDel_mul p B.eval, ← rectRowDel_mul p (B.eval * R_trail), Matrix.mul_assoc]
  have hdel := deflateStageMatrix_orthog_left_sv_rank htn htm d e (B.eval * R_trail)
    (cycleToEndPerm_mem_orthogonalGroup n' p)
  rw [← mul_embedSubblockOrthog_transpose_left,
    deflateStageMatrix_cycleZeroRow_shrink htn htm p d e _ hrow0, ← hdel_eq] at hdel
  have hB_del := isTotallyNonnegRect_deleteRow p (B.isTotallyNonnegRect hB_nn)
  have hpert_prod := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hB_del hR_cn hpert
    (refl_step μ R_trail)
  rw [Nat.add_zero] at hpert_prod
  obtain ⟨hrank, hsv⟩ := sv_rank_of_minor_pert hμ0 hμ1 h2Nμ (n₀ := n₀) (by omega) htm hd he
    (hB_del.mul hR_cn) hpert_prod
  exact ⟨hrank.trans hdel.1, fun i ↦ by have hs := hsv i; rwa [hdel.2] at hs⟩

private lemma outerCol_del_sv_rank {n₀ n_K t n' r' m' N_step : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (h2Nμ : 2 * (N_step : ℝ) * μ < 1) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p) (q : Fin m')
    (hq1 : 1 ≤ (q : ℕ)) (hq_lt : (q : ℕ) + 1 < m') (hr : 0 < r') {B : BDRep r' m' ℝ}
    (hB_nn : B.IsNonneg) (h0 : B.gBar ⟨0, hr⟩ ⟨(q : ℕ) + 1, hq_lt⟩ = 0)
    {B' : BDRep r' (m' - 1) ℝ} {L_trail : Matrix (Fin n') (Fin r') ℝ}
    (hL_cn : L_trail.IsTotallyNonnegRect)
    (hpert : HasRelMinorPerturb (stepRelBound N_step μ) (deleteCol q B.eval) B'.eval) :
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (L_trail * B.eval)
    let M_out := deflateStageMatrix n₀ n_K t n' (m' - 1) htn (by omega) d e (L_trail * B'.eval)
    M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N_step μ
      ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  have hcol0 : ∀ i : Fin n', (L_trail * B.eval) i q = 0 := fun i ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [show q = ⟨(⟨(q : ℕ) + 1, hq_lt⟩ : Fin m').val - 1, by omega⟩ from Fin.ext rfl,
      B.eval_col_eq_zero_of_gBar_firstRow_eq_zero (by dsimp; omega) (fun _ ↦ h0) s, mul_zero]
  have hdel_eq : L_trail * deleteCol q B.eval = deleteCol q (L_trail * B.eval) := by
    rw [← mul_rectColDel q B.eval, ← mul_rectColDel q (L_trail * B.eval), Matrix.mul_assoc]
  have hQ0 : ∀ hm' : 0 < m',
      (∀ a : Fin m', cycleToEndPerm m' q ℝ a ⟨0, hm'⟩ = if (a : ℕ) = 0 then 1 else 0) ∧
      (∀ b : Fin m', cycleToEndPerm m' q ℝ ⟨0, hm'⟩ b = if (b : ℕ) = 0 then 1 else 0) :=
    fun hm' ↦ ⟨fun a ↦ by rw [cycleToEndPerm_apply, ite_eq_left (by dsimp; omega)], fun b ↦ by
      rw [cycleToEndPerm_apply]; by_cases hb0 : (b : ℕ) = 0
      · rw [ite_eq_left hb0, ite_eq_left (by omega), ite_eq_left (by dsimp; omega)]
      · rw [ite_eq_right hb0]; by_cases h1 : (b : ℕ) < (q : ℕ)
        · rw [ite_eq_left h1]; exact ite_eq_right (by dsimp; omega)
        · rw [ite_eq_right h1]; by_cases h2 : (b : ℕ) + 1 < m'
          · rw [ite_eq_left h2]; exact ite_eq_right (by dsimp; omega)
          · rw [ite_eq_right h2]
            exact ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hdel := deflateStageMatrix_orthog_right_sv_rank htn htm d e (L_trail * B.eval)
    (cycleToEndPerm_mem_orthogonalGroup m' q) hQ0
  rw [← deflateStageMatrix_mul_embedSubblockOrthog_right htn htm d e _ _ (Or.inl hQ0),
    deflateStageMatrix_cycleZeroCol_shrink htn htm q d e _ hcol0 (Or.inl hq1), ← hdel_eq] at hdel
  have hB_del := isTotallyNonnegRect_deleteCol q (B.isTotallyNonnegRect hB_nn)
  have hpert_prod := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hL_cn hB_del
    (refl_step μ L_trail) hpert
  rw [Nat.zero_add] at hpert_prod
  obtain ⟨hrank, hsv⟩ := sv_rank_of_minor_pert hμ0 hμ1 h2Nμ (n_K := n_K) htn (by omega) hd he
    (hL_cn.mul hB_del) hpert_prod
  exact ⟨hrank.trans hdel.1, fun i ↦ by have hs := hsv i; rwa [hdel.2] at hs⟩

private lemma innerDelete_twoFactor_step {n' r' m' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (p : Fin r')
    {B₂₀ B₂ : BDRep n' r' ℝ} {B₁₀ B₁ : BDRep r' m' ℝ} (hB₂₀ : B₂₀.IsNonneg)
    (hB₂₀_u : B₂₀.IsUnitNormalized) (hps₂ : B₂₀.PosScaled B₂) (hB₁₀ : B₁₀.IsNonneg)
    (hB₁₀_u : B₁₀.IsUnitNormalized) (hps₁ : B₁₀.PosScaled B₁)
    (hp0 : (∀ j : Fin m', B₁.eval p j = 0) ∨ (∀ i : Fin n', B₂.eval i p = 0)) :
    let B₂'₀ := deleteColBDFL p B₂₀ RoundEnv.zero; let B₁'₀ := deleteRowBDFL p B₁₀ RoundEnv.zero
    let B₂' := deleteColBDFL p B₂ (ρ.sub 0); let B₁' := deleteRowBDFL p B₁ (ρ.sub 1)
    B₂'₀.IsNonneg ∧ B₂'₀.IsUnitNormalized ∧ B₂'₀.PosScaled B₂' ∧ B₁'₀.IsNonneg ∧
      B₁'₀.IsUnitNormalized ∧ B₁'₀.PosScaled B₁' ∧
      HasRelMinorPerturb (stepRelBound (60 * (r' - 1) * (n' + m' + 2)) μ)
        (B₂.eval * B₁.eval) (B₂'.eval * B₁'.eval) := by
  obtain ⟨h20_nn, h20_u, _, h2_ps, _, h2_pert⟩ :=
    deleteColBDFL_spec p hμ0 hμ1 (hρ.sub 0) hB₂₀ hB₂₀_u hps₂
  obtain ⟨h10_nn, h10_u, _, h1_ps, _, h1_pert⟩ :=
    deleteRowBDFL_spec p hμ0 hμ1 (hρ.sub 1) hB₁₀ hB₁₀_u hps₁
  have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (isTotallyNonnegRect_deleteCol p (B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)))
    (isTotallyNonnegRect_deleteRow p (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀)))
    h2_pert h1_pert
  rw [innerProduct_deleteCol_deleteRow_eq B₂.eval B₁.eval p hp0,
    show 60 * (r' - 1) * (n' + 1) + 60 * (r' - 1) * (m' + 1) =
      60 * (r' - 1) * (n' + m' + 2) by ring] at hmul
  exact ⟨h20_nn, h20_u, h2_ps, h10_nn, h10_u, h1_ps, hmul⟩

end Helpers

/-! ### 2. Floating-Point Outer Zero-Row Scan Along Column `0` -/

section OuterRowScanFL

/-- Floating-point recursive zero-row deletion scan along column `0` of `B : BDRep n' m' ℝ`. -/
def deleteZeroRowsFromFirstColBDFL {m' : ℕ} :
    ℕ → ∀ (n' : ℕ), BDRep n' m' ℝ → RoundEnv → Σ n1, BDRep n1 m' ℝ
  | 0, n', B, _ | 1, n', B, _ => ⟨n', B⟩
  | k + 2, n', B, ρ =>
    if hm : 0 < m' then if hk : k + 1 < n' then
      if B.gBar ⟨k + 1, hk⟩ ⟨0, hm⟩ = 0 then
        deleteZeroRowsFromFirstColBDFL (k + 1) (n' - 1)
          (deleteRowBDFL ⟨k, by omega⟩ B (ρ.sub 0)) (ρ.sub 1)
      else deleteZeroRowsFromFirstColBDFL (k + 1) n' B (ρ.sub 1)
    else ⟨n', B⟩ else ⟨n', B⟩

/-- Row-count bound for `deleteZeroRowsFromFirstColBDFL`. -/
theorem deleteZeroRowsFromFirstColBDFL_le {m' : ℕ} :
    ∀ (k n' : ℕ) (B : BDRep n' m' ℝ) (ρ : RoundEnv),
      (deleteZeroRowsFromFirstColBDFL k n' B ρ).1 ≤ n'
  | 0, _, _, _ | 1, _, _, _ => le_rfl
  | k + 2, n', B, ρ => by
    dsimp only [deleteZeroRowsFromFirstColBDFL]; split_ifs
    · exact Nat.le_trans (deleteZeroRowsFromFirstColBDFL_le (k + 1) (n' - 1) _ _) (Nat.sub_le _ 1)
    · exact deleteZeroRowsFromFirstColBDFL_le (k + 1) n' B (ρ.sub 1)
    · exact le_rfl
    · exact le_rfl

/-- Active dimension bound `t + n1 ≤ n₀` preserved by `deleteZeroRowsFromFirstColBDFL`. -/
theorem deleteZeroRowsFromFirstColBDFL_htn {n₀ t m' k n' : ℕ}
    (htn : t + n' ≤ n₀) (B : BDRep n' m' ℝ) (ρ : RoundEnv) :
    t + (deleteZeroRowsFromFirstColBDFL k n' B ρ).1 ≤ n₀ :=
  Nat.le_trans (Nat.add_le_add_left (deleteZeroRowsFromFirstColBDFL_le k n' B ρ) t) htn

/-- Full floating-point specification of `deleteZeroRowsFromFirstColBDFL` with right factor
`R_trail` (`deflateStageMatrix` rank and `SVRelApprox` singular-value bounds). -/
theorem deleteZeroRowsFromFirstColBDFL_twoFactor_spec {n₀ n_K t r' m' : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (htm : t + m' ≤ n_K) {d e : Fin t → ℝ}
    (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p) {R_trail : Matrix (Fin r') (Fin m') ℝ}
    (hR_cn : R_trail.IsTotallyNonnegRect) :
    ∀ (k n' : ℕ), k ≤ n' → ∀ (htn : t + n' ≤ n₀) {ρ : RoundEnv}, ρ.BoundedBy μ →
      ∀ {B₀ B : BDRep n' r' ℝ}, B₀.IsNonneg → B₀.IsUnitNormalized → B₀.PosScaled B →
      (∀ i : Fin n', k ≤ (i : ℕ) → ∀ hr : 0 < r', B.gBar i ⟨0, hr⟩ = 1) →
      let res := deleteZeroRowsFromFirstColBDFL k n' B ρ
      let res₀ := deleteZeroRowsFromFirstColBDFL k n' B₀ RoundEnv.zero
      let N_cost := 60 * (n' - res.1) * n' * (r' + 1)
      2 * (N_cost : ℝ) * μ < 1 →
      res.1 ≤ n' ∧ res₀.1 = res.1 ∧ res₀.2.IsNonneg ∧ res₀.2.IsUnitNormalized ∧
        (∀ hn1 : res₀.1 = res.1, (res₀.2.castDim hn1 rfl).PosScaled res.2) ∧
        res.2.IsNonneg ∧ res.2.IsUnitNormalized ∧ res.2.HasUnitFirstColBar ∧
        ∀ htn1 : t + res.1 ≤ n₀,
          let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (B.eval * R_trail)
          let M_out := deflateStageMatrix n₀ n_K t res.1 m' htn1 htm d e (res.2.eval * R_trail)
          M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N_cost μ
            ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) :=
  fun k ↦ match k with
  | 0 | 1 => fun _ _ _ _ _ _ _ hB₀ hB₀_u hps htail h2Nμ ↦
    ⟨le_rfl, rfl, hB₀, hB₀_u, fun _ ↦ hps, hps.isNonneg hB₀, hps.sameSign.isUnitNormalized hB₀_u,
      hasUnitFirstColBar_of_tail (by omega) htail,
      fun _ ↦ ⟨rfl, fun _ ↦ (SVRelApprox.refl μ _).mono (Nat.zero_le _) hμ0 h2Nμ⟩⟩
  | k + 2 => fun n' hkn htn ρ hρ B₀ B hB₀ hB₀_u hps htail h2Nμ ↦ by
    have hB_nn := hps.isNonneg hB₀; have hB_u := hps.sameSign.isUnitNormalized hB₀_u
    have hk : k + 1 < n' := by omega
    by_cases hr : 0 < r'
    · by_cases h0 : B.gBar ⟨k + 1, hk⟩ ⟨0, hr⟩ = 0
      · have h0₀ : B₀.gBar ⟨k + 1, hk⟩ ⟨0, hr⟩ = 0 := by rw [← hps.gBar_eq]; exact h0
        let p : Fin n' := ⟨k, by omega⟩; let B' := deleteRowBDFL p B (ρ.sub 0)
        have hstep : deleteZeroRowsFromFirstColBDFL (k + 2) n' B ρ =
            deleteZeroRowsFromFirstColBDFL (k + 1) (n' - 1) B' (ρ.sub 1) := by
          dsimp only [deleteZeroRowsFromFirstColBDFL]
          rw [dite_eq_left hr, dite_eq_left hk, ite_eq_left h0]
        have hstep₀ : deleteZeroRowsFromFirstColBDFL (k + 2) n' B₀ RoundEnv.zero =
            deleteZeroRowsFromFirstColBDFL (k + 1) (n' - 1)
              (deleteRowBDFL p B₀ RoundEnv.zero) RoundEnv.zero := by
          dsimp only [deleteZeroRowsFromFirstColBDFL]
          rw [dite_eq_left hr, dite_eq_left hk, ite_eq_left h0₀]; simp only [p, RoundEnv.sub_zero]
        have hsum_le := scan_cost_le n' _ (r' + 1) (by omega)
          (deleteZeroRowsFromFirstColBDFL_le (k + 1) (n' - 1) B' (ρ.sub 1))
        have h2Nμ' : 2 * ((60 * (n' - (deleteZeroRowsFromFirstColBDFL (k + 1) (n' - 1)
            B' (ρ.sub 1)).1) * n' * (r' + 1) : ℕ) : ℝ) * μ < 1 := by
          simpa only [hstep] using h2Nμ
        obtain ⟨h2N_step, h2N_rec, h2N_sum⟩ := two_mul_cast_lt_one_of_add hμ0 hsum_le h2Nμ'
        obtain ⟨h0'_nn, h0'_u, _, hps', _, hpert⟩ :=
          deleteRowBDFL_spec p hμ0 hμ1 (hρ.sub 0) hB₀ hB₀_u hps
        have htail' : ∀ i : Fin (n' - 1), k + 1 ≤ (i : ℕ) → ∀ hr' : 0 < r',
            B'.gBar i ⟨0, hr'⟩ = 1 := fun i hik hr' ↦ deleteRowBDFL_firstCol_tail p hμ1 (hρ.sub 0)
          hB_u (fun u v hv hu ↦ by rw [show v = ⟨0, hr⟩ from Fin.ext hv]; exact htail u hu hr)
          i ⟨0, hr'⟩ rfl hik
        obtain ⟨ih_le, ih_eq, ih0_nn, ih0_u, ih_ps, ih_nn, ih_u, ih_bar, ih_sv⟩ :=
          deleteZeroRowsFromFirstColBDFL_twoFactor_spec hμ0 hμ1 htm hd he hR_cn (k + 1)
            (n' - 1) (by omega) (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le n' 1) t) htn)
            (hρ.sub 1) h0'_nn h0'_u hps' htail' h2N_rec
        obtain ⟨hrank_step, hsv_step⟩ := outerRow_del_sv_rank hμ0 hμ1 h2N_step htn htm hd he
          p hk hr hB_nn h0 hR_cn hpert
        dsimp only; rw [hstep, hstep₀]
        refine ⟨Nat.le_trans ih_le (Nat.sub_le n' 1), ih_eq, ih0_nn, ih0_u, ih_ps, ih_nn, ih_u,
          ih_bar, fun htn1 ↦ ?_⟩
        obtain ⟨hrank_rec, hsv_rec⟩ := ih_sv htn1
        exact ⟨hrank_rec.trans hrank_step, fun i ↦
          ((hsv_step i).trans hμ0 h2N_sum (hsv_rec i)).mono hsum_le hμ0 h2Nμ'⟩
      · have h0₀ : B₀.gBar ⟨k + 1, hk⟩ ⟨0, hr⟩ ≠ 0 := by rw [← hps.gBar_eq]; exact h0
        have hstep : deleteZeroRowsFromFirstColBDFL (k + 2) n' B ρ =
            deleteZeroRowsFromFirstColBDFL (k + 1) n' B (ρ.sub 1) := by
          dsimp only [deleteZeroRowsFromFirstColBDFL]
          rw [dite_eq_left hr, dite_eq_left hk, ite_eq_right h0]
        have hstep₀ : deleteZeroRowsFromFirstColBDFL (k + 2) n' B₀ RoundEnv.zero =
            deleteZeroRowsFromFirstColBDFL (k + 1) n' B₀ RoundEnv.zero := by
          dsimp only [deleteZeroRowsFromFirstColBDFL]
          rw [dite_eq_left hr, dite_eq_left hk, ite_eq_right h0₀, RoundEnv.sub_zero]
        have ih := deleteZeroRowsFromFirstColBDFL_twoFactor_spec hμ0 hμ1 htm hd he hR_cn (k + 1)
          n' (by omega) htn (hρ.sub 1) hB₀ hB₀_u hps (tail_step_row hr hk hB_u h0 htail)
        dsimp only at ih ⊢; rw [hstep, hstep₀]; rw [hstep] at h2Nμ; exact ih h2Nμ
    · rw [show deleteZeroRowsFromFirstColBDFL (k + 2) n' B ρ = ⟨n', B⟩ by
        dsimp only [deleteZeroRowsFromFirstColBDFL]; rw [dite_eq_right hr]] at h2Nμ ⊢
      rw [show deleteZeroRowsFromFirstColBDFL (k + 2) n' B₀ RoundEnv.zero = ⟨n', B₀⟩ by
        dsimp only [deleteZeroRowsFromFirstColBDFL]; rw [dite_eq_right hr]]
      exact ⟨le_rfl, rfl, hB₀, hB₀_u, fun _ ↦ hps, hB_nn, hB_u,
        (BDRep.hasUnitFirstColBar_def B).mpr fun _ j ↦ absurd (by have := j.2; omega) hr,
        fun _ ↦ ⟨rfl, fun _ ↦ (SVRelApprox.refl μ _).mono (Nat.zero_le _) hμ0 h2Nμ⟩⟩

/-- Single-factor specialization of `deleteZeroRowsFromFirstColBDFL_twoFactor_spec`
(`R_trail = 1`). -/
theorem deleteZeroRowsFromFirstColBDFL_stage_sv {n₀ n_K t m' : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (htm : t + m' ≤ n_K) {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    (k n' : ℕ) (hkn : k ≤ n') (htn : t + n' ≤ n₀) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    {B₀ B : BDRep n' m' ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hps : B₀.PosScaled B)
    (htail : ∀ i : Fin n', k ≤ (i : ℕ) → ∀ hm : 0 < m', B.gBar i ⟨0, hm⟩ = 1) :
    let res := deleteZeroRowsFromFirstColBDFL k n' B ρ
    let res₀ := deleteZeroRowsFromFirstColBDFL k n' B₀ RoundEnv.zero
    let N_cost := 60 * (n' - res.1) * n' * (m' + 1)
    2 * (N_cost : ℝ) * μ < 1 →
    res.1 ≤ n' ∧ res₀.1 = res.1 ∧ res₀.2.IsNonneg ∧ res₀.2.IsUnitNormalized ∧
      (∀ hn1 : res₀.1 = res.1, (res₀.2.castDim hn1 rfl).PosScaled res.2) ∧
      res.2.IsNonneg ∧ res.2.IsUnitNormalized ∧ res.2.HasUnitFirstColBar ∧
      ∀ htn1 : t + res.1 ≤ n₀,
        let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval
        let M_out := deflateStageMatrix n₀ n_K t res.1 m' htn1 htm d e res.2.eval
        M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N_cost μ
          ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  simpa only [Matrix.mul_one] using deleteZeroRowsFromFirstColBDFL_twoFactor_spec hμ0 hμ1 htm hd
    he (isTotallyNonnegRect_one m') k n' hkn htn hρ hB₀ hB₀_u hps htail

end OuterRowScanFL

/-! ### 3. Floating-Point Outer Zero-Column Scan Along Row `0` (`j ≥ 2`) -/

section OuterColScanFL

/-- Floating-point recursive zero-column deletion scan along row `0` (`j ≥ 2`) of
`B : BDRep n' m' ℝ`, keeping column `0` untouched. -/
def deleteZeroColsFromFirstRowBDFL {n' : ℕ} :
    ℕ → ∀ (m' : ℕ), BDRep n' m' ℝ → RoundEnv → Σ m1, BDRep n' m1 ℝ
  | 0, m', B, _ | 1, m', B, _ | 2, m', B, _ => ⟨m', B⟩
  | k + 3, m', B, ρ =>
    if hn : 0 < n' then if hk : k + 2 < m' then
      if B.gBar ⟨0, hn⟩ ⟨k + 2, hk⟩ = 0 then
        deleteZeroColsFromFirstRowBDFL (k + 2) (m' - 1)
          (deleteColBDFL ⟨k + 1, by omega⟩ B (ρ.sub 0)) (ρ.sub 1)
      else deleteZeroColsFromFirstRowBDFL (k + 2) m' B (ρ.sub 1)
    else ⟨m', B⟩ else ⟨m', B⟩

/-- Column-count bound for `deleteZeroColsFromFirstRowBDFL`. -/
theorem deleteZeroColsFromFirstRowBDFL_le {n' : ℕ} :
    ∀ (k m' : ℕ) (B : BDRep n' m' ℝ) (ρ : RoundEnv),
      (deleteZeroColsFromFirstRowBDFL k m' B ρ).1 ≤ m'
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ => le_rfl
  | k + 3, m', B, ρ => by
    dsimp only [deleteZeroColsFromFirstRowBDFL]; split_ifs
    · exact Nat.le_trans (deleteZeroColsFromFirstRowBDFL_le (k + 2) (m' - 1) _ _) (Nat.sub_le _ 1)
    · exact deleteZeroColsFromFirstRowBDFL_le (k + 2) m' B (ρ.sub 1)
    · exact le_rfl
    · exact le_rfl

/-- Active dimension bound `t + m1 ≤ n_K` preserved by `deleteZeroColsFromFirstRowBDFL`. -/
theorem deleteZeroColsFromFirstRowBDFL_htm {n_K t n' k m' : ℕ}
    (htm : t + m' ≤ n_K) (B : BDRep n' m' ℝ) (ρ : RoundEnv) :
    t + (deleteZeroColsFromFirstRowBDFL k m' B ρ).1 ≤ n_K :=
  Nat.le_trans (Nat.add_le_add_left (deleteZeroColsFromFirstRowBDFL_le k m' B ρ) t) htm

/-- Full floating-point specification of `deleteZeroColsFromFirstRowBDFL` with left factor
`L_trail` (`deflateStageMatrix` rank and `SVRelApprox` singular-value bounds). -/
theorem deleteZeroColsFromFirstRowBDFL_twoFactor_spec {n₀ n_K t n' r' : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (htn : t + n' ≤ n₀) {d e : Fin t → ℝ}
    (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p) {L_trail : Matrix (Fin n') (Fin r') ℝ}
    (hL_cn : L_trail.IsTotallyNonnegRect) :
    ∀ (k m' : ℕ), k ≤ m' → ∀ (htm : t + m' ≤ n_K) {ρ : RoundEnv}, ρ.BoundedBy μ →
      ∀ {B₀ B : BDRep r' m' ℝ}, B₀.IsNonneg → B₀.IsUnitNormalized → B₀.PosScaled B →
      B.HasZeroFirstColSubdiag →
      (∀ j : Fin m', k ≤ (j : ℕ) → ∀ hr : 0 < r', B.gBar ⟨0, hr⟩ j = 1) →
      let res := deleteZeroColsFromFirstRowBDFL k m' B ρ
      let res₀ := deleteZeroColsFromFirstRowBDFL k m' B₀ RoundEnv.zero
      let N_cost := 60 * (m' - res.1) * m' * (r' + 1)
      2 * (N_cost : ℝ) * μ < 1 →
      res.1 ≤ m' ∧ res₀.1 = res.1 ∧ res₀.2.IsNonneg ∧ res₀.2.IsUnitNormalized ∧
        (∀ hm1 : res₀.1 = res.1, (res₀.2.castDim rfl hm1).PosScaled res.2) ∧
        res.2.IsNonneg ∧ res.2.IsUnitNormalized ∧ res.2.HasZeroFirstColSubdiag ∧
        res.2.HasUnitFirstRowBarFrom 2 ∧
        ∀ htm1 : t + res.1 ≤ n_K,
          let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (L_trail * B.eval)
          let M_out := deflateStageMatrix n₀ n_K t n' res.1 htn htm1 d e (L_trail * res.2.eval)
          M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N_cost μ
            ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) :=
  fun k ↦ match k with
  | 0 | 1 | 2 => fun _ _ _ _ _ _ _ hB₀ hB₀_u hps hcol0 htail h2Nμ ↦
    ⟨le_rfl, rfl, hB₀, hB₀_u, fun _ ↦ hps, hps.isNonneg hB₀, hps.sameSign.isUnitNormalized hB₀_u,
      hcol0, hasUnitFirstRowBarFrom_of_tail (by omega) htail,
      fun _ ↦ ⟨rfl, fun _ ↦ (SVRelApprox.refl μ _).mono (Nat.zero_le _) hμ0 h2Nμ⟩⟩
  | k + 3 => fun m' hkm htm ρ hρ B₀ B hB₀ hB₀_u hps hcol0 htail h2Nμ ↦ by
    have hB_nn := hps.isNonneg hB₀; have hB_u := hps.sameSign.isUnitNormalized hB₀_u
    have hk : k + 2 < m' := by omega
    by_cases hr : 0 < r'
    · by_cases h0 : B.gBar ⟨0, hr⟩ ⟨k + 2, hk⟩ = 0
      · have h0₀ : B₀.gBar ⟨0, hr⟩ ⟨k + 2, hk⟩ = 0 := by rw [← hps.gBar_eq]; exact h0
        let q : Fin m' := ⟨k + 1, by omega⟩; let B' := deleteColBDFL q B (ρ.sub 0)
        have hstep : deleteZeroColsFromFirstRowBDFL (k + 3) m' B ρ =
            deleteZeroColsFromFirstRowBDFL (k + 2) (m' - 1) B' (ρ.sub 1) := by
          dsimp only [deleteZeroColsFromFirstRowBDFL]
          rw [dite_eq_left hr, dite_eq_left hk, ite_eq_left h0]
        have hstep₀ : deleteZeroColsFromFirstRowBDFL (k + 3) m' B₀ RoundEnv.zero =
            deleteZeroColsFromFirstRowBDFL (k + 2) (m' - 1)
              (deleteColBDFL q B₀ RoundEnv.zero) RoundEnv.zero := by
          dsimp only [deleteZeroColsFromFirstRowBDFL]
          rw [dite_eq_left hr, dite_eq_left hk, ite_eq_left h0₀]; simp only [q, RoundEnv.sub_zero]
        have hsum_le := scan_cost_le m' _ (r' + 1) (by omega)
          (deleteZeroColsFromFirstRowBDFL_le (k + 2) (m' - 1) B' (ρ.sub 1))
        have h2Nμ' : 2 * ((60 * (m' - (deleteZeroColsFromFirstRowBDFL (k + 2) (m' - 1)
            B' (ρ.sub 1)).1) * m' * (r' + 1) : ℕ) : ℝ) * μ < 1 := by
          simpa only [hstep] using h2Nμ
        obtain ⟨h2N_step, h2N_rec, h2N_sum⟩ := two_mul_cast_lt_one_of_add hμ0 hsum_le h2Nμ'
        obtain ⟨h0'_nn, h0'_u, _, hps', _, hpert⟩ :=
          deleteColBDFL_spec q hμ0 hμ1 (hρ.sub 0) hB₀ hB₀_u hps
        have hcol0' := deleteColBDFL_hasZeroFirstColSubdiag (c := q) (by change 1 ≤ k + 1; omega)
          hB_u (ρ.sub 0) hcol0
        have htail' : ∀ j : Fin (m' - 1), k + 2 ≤ (j : ℕ) → ∀ hr' : 0 < r',
            B'.gBar ⟨0, hr'⟩ j = 1 := fun j hjk hr' ↦ deleteColBDFL_firstRow_tail q hμ1 (hρ.sub 0)
          hB_u (fun u v hu hv ↦ by rw [show u = ⟨0, hr⟩ from Fin.ext hu]; exact htail v hv hr)
          ⟨0, hr'⟩ j rfl hjk
        obtain ⟨ih_le, ih_eq, ih0_nn, ih0_u, ih_ps, ih_nn, ih_u, ih_col, ih_bar, ih_sv⟩ :=
          deleteZeroColsFromFirstRowBDFL_twoFactor_spec hμ0 hμ1 htn hd he hL_cn (k + 2)
            (m' - 1) (by omega) (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le m' 1) t) htm)
            (hρ.sub 1) h0'_nn h0'_u hps' hcol0' htail' h2N_rec
        obtain ⟨hrank_step, hsv_step⟩ := outerCol_del_sv_rank hμ0 hμ1 h2N_step htn htm hd he
          q (by change 1 ≤ k + 1; omega) hk hr hB_nn h0 hL_cn hpert
        dsimp only; rw [hstep, hstep₀]
        refine ⟨Nat.le_trans ih_le (Nat.sub_le m' 1), ih_eq, ih0_nn, ih0_u, ih_ps, ih_nn, ih_u,
          ih_col, ih_bar, fun htm1 ↦ ?_⟩
        obtain ⟨hrank_rec, hsv_rec⟩ := ih_sv htm1
        exact ⟨hrank_rec.trans hrank_step, fun i ↦
          ((hsv_step i).trans hμ0 h2N_sum (hsv_rec i)).mono hsum_le hμ0 h2Nμ'⟩
      · have h0₀ : B₀.gBar ⟨0, hr⟩ ⟨k + 2, hk⟩ ≠ 0 := by rw [← hps.gBar_eq]; exact h0
        have hstep : deleteZeroColsFromFirstRowBDFL (k + 3) m' B ρ =
            deleteZeroColsFromFirstRowBDFL (k + 2) m' B (ρ.sub 1) := by
          dsimp only [deleteZeroColsFromFirstRowBDFL]
          rw [dite_eq_left hr, dite_eq_left hk, ite_eq_right h0]
        have hstep₀ : deleteZeroColsFromFirstRowBDFL (k + 3) m' B₀ RoundEnv.zero =
            deleteZeroColsFromFirstRowBDFL (k + 2) m' B₀ RoundEnv.zero := by
          dsimp only [deleteZeroColsFromFirstRowBDFL]
          rw [dite_eq_left hr, dite_eq_left hk, ite_eq_right h0₀, RoundEnv.sub_zero]
        have ih := deleteZeroColsFromFirstRowBDFL_twoFactor_spec hμ0 hμ1 htn hd he hL_cn (k + 2)
          m' (by omega) htm (hρ.sub 1) hB₀ hB₀_u hps hcol0 (tail_step_col hr hk hB_u h0 htail)
        dsimp only at ih ⊢; rw [hstep, hstep₀]; rw [hstep] at h2Nμ; exact ih h2Nμ
    · rw [show deleteZeroColsFromFirstRowBDFL (k + 3) m' B ρ = ⟨m', B⟩ by
        dsimp only [deleteZeroColsFromFirstRowBDFL]; rw [dite_eq_right hr]] at h2Nμ ⊢
      rw [show deleteZeroColsFromFirstRowBDFL (k + 3) m' B₀ RoundEnv.zero = ⟨m', B₀⟩ by
        dsimp only [deleteZeroColsFromFirstRowBDFL]; rw [dite_eq_right hr]]
      exact ⟨le_rfl, rfl, hB₀, hB₀_u, fun _ ↦ hps, hB_nn, hB_u, hcol0,
        (BDRep.hasUnitFirstRowBarFrom_def 2 B).mpr fun i _ ↦ absurd (by have := i.2; omega) hr,
        fun _ ↦ ⟨rfl, fun _ ↦ (SVRelApprox.refl μ _).mono (Nat.zero_le _) hμ0 h2Nμ⟩⟩

/-- Single-factor specialization of `deleteZeroColsFromFirstRowBDFL_twoFactor_spec`
(`L_trail = 1`). -/
theorem deleteZeroColsFromFirstRowBDFL_stage_sv {n₀ n_K t n' : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (htn : t + n' ≤ n₀) {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    (k m' : ℕ) (hkm : k ≤ m') (htm : t + m' ≤ n_K) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    {B₀ B : BDRep n' m' ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hps : B₀.PosScaled B) (hcol0 : B.HasZeroFirstColSubdiag)
    (htail : ∀ j : Fin m', k ≤ (j : ℕ) → ∀ hn : 0 < n', B.gBar ⟨0, hn⟩ j = 1) :
    let res := deleteZeroColsFromFirstRowBDFL k m' B ρ
    let res₀ := deleteZeroColsFromFirstRowBDFL k m' B₀ RoundEnv.zero
    let N_cost := 60 * (m' - res.1) * m' * (n' + 1)
    2 * (N_cost : ℝ) * μ < 1 →
    res.1 ≤ m' ∧ res₀.1 = res.1 ∧ res₀.2.IsNonneg ∧ res₀.2.IsUnitNormalized ∧
      (∀ hm1 : res₀.1 = res.1, (res₀.2.castDim rfl hm1).PosScaled res.2) ∧
      res.2.IsNonneg ∧ res.2.IsUnitNormalized ∧ res.2.HasZeroFirstColSubdiag ∧
      res.2.HasUnitFirstRowBarFrom 2 ∧
      ∀ htm1 : t + res.1 ≤ n_K,
        let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval
        let M_out := deflateStageMatrix n₀ n_K t n' res.1 htn htm1 d e res.2.eval
        M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N_cost μ
          ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  simpa only [Matrix.one_mul] using deleteZeroColsFromFirstRowBDFL_twoFactor_spec hμ0 hμ1 htn hd
    he (isTotallyNonnegRect_one n') k m' hkm htm hρ hB₀ hB₀_u hps hcol0 htail

end OuterColScanFL

/-! ### 4. Floating-Point Inner Zero-Row/Column Scan Along Column `0` of `B₁` -/

section InnerRowColScanFL

/-- Floating-point recursive inner zero-row/column deletion scan along column `0` of `B₁`. -/
def deleteZeroInnerRowsColBDFL {n' m' : ℕ} :
    ℕ → ∀ (r' : ℕ), BDRep n' r' ℝ → BDRep r' m' ℝ → RoundEnv → Σ r1, BDRep n' r1 ℝ × BDRep r1 m' ℝ
  | 0, r', B₂, B₁, _ | 1, r', B₂, B₁, _ => ⟨r', B₂, B₁⟩
  | k + 2, r', B₂, B₁, ρ =>
    if hm : 0 < m' then if hk : k + 1 < r' then
      if B₁.gBar ⟨k + 1, hk⟩ ⟨0, hm⟩ = 0 then
        let p : Fin r' := ⟨k, by omega⟩
        deleteZeroInnerRowsColBDFL (k + 1) (r' - 1)
          (deleteColBDFL p B₂ (ρ.sub 0)) (deleteRowBDFL p B₁ (ρ.sub 1)) (ρ.sub 2)
      else deleteZeroInnerRowsColBDFL (k + 1) r' B₂ B₁ (ρ.sub 2)
    else ⟨r', B₂, B₁⟩ else ⟨r', B₂, B₁⟩

/-- Bounds and positivity preservation for `deleteZeroInnerRowsColBDFL`. -/
theorem deleteZeroInnerRowsColBDFL_bounds {n' m' : ℕ} :
    ∀ (k r' : ℕ) (B₂ : BDRep n' r' ℝ) (B₁ : BDRep r' m' ℝ) (ρ : RoundEnv),
      let res := deleteZeroInnerRowsColBDFL k r' B₂ B₁ ρ; res.1 ≤ r' ∧ (0 < r' → 0 < res.1)
  | 0, _, _, _, _ | 1, _, _, _, _ => ⟨le_rfl, id⟩
  | k + 2, r', B₂, B₁, ρ => by
    dsimp only [deleteZeroInnerRowsColBDFL]; split_ifs
    · have ih := deleteZeroInnerRowsColBDFL_bounds (k + 1) (r' - 1)
        (deleteColBDFL ⟨k, by omega⟩ B₂ (ρ.sub 0)) (deleteRowBDFL ⟨k, by omega⟩ B₁ (ρ.sub 1))
        (ρ.sub 2)
      exact ⟨by omega, fun _ ↦ ih.2 (by omega)⟩
    · exact deleteZeroInnerRowsColBDFL_bounds (k + 1) r' B₂ B₁ (ρ.sub 2)
    · exact ⟨le_rfl, id⟩
    · exact ⟨le_rfl, id⟩

/-- Full floating-point specification of `deleteZeroInnerRowsColBDFL`. -/
theorem deleteZeroInnerRowsColBDFL_spec {n' m' : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∀ (k r' : ℕ), k ≤ r' → ∀ {ρ : RoundEnv}, ρ.BoundedBy μ →
      ∀ {B₂₀ B₂ : BDRep n' r' ℝ} {B₁₀ B₁ : BDRep r' m' ℝ},
      B₂₀.IsNonneg → B₂₀.IsUnitNormalized → B₂₀.PosScaled B₂ →
      B₁₀.IsNonneg → B₁₀.IsUnitNormalized → B₁₀.PosScaled B₁ →
      (∀ i : Fin r', k ≤ (i : ℕ) → ∀ hm : 0 < m', B₁.gBar i ⟨0, hm⟩ = 1) →
      let res := deleteZeroInnerRowsColBDFL k r' B₂ B₁ ρ
      let res₀ := deleteZeroInnerRowsColBDFL k r' B₂₀ B₁₀ RoundEnv.zero
      let N_cost := 60 * (r' - res.1) * r' * (n' + m' + 2)
      res.1 ≤ r' ∧ (0 < r' → 0 < res.1) ∧ res₀.1 = res.1 ∧
        res₀.2.1.IsNonneg ∧ res₀.2.1.IsUnitNormalized ∧ res₀.2.2.IsNonneg ∧
        res₀.2.2.IsUnitNormalized ∧ (∀ hr1 : res₀.1 = res.1,
          (res₀.2.1.castDim rfl hr1).PosScaled res.2.1 ∧
          (res₀.2.2.castDim hr1 rfl).PosScaled res.2.2) ∧
        res.2.1.IsNonneg ∧ res.2.1.IsUnitNormalized ∧ res.2.2.IsNonneg ∧
        res.2.2.IsUnitNormalized ∧ res.2.2.HasUnitFirstColBar ∧
        HasRelMinorPerturb (stepRelBound N_cost μ) (B₂.eval * B₁.eval)
          (res.2.1.eval * res.2.2.eval) := fun k ↦
  match k with
  | 0 | 1 => fun r' _ ρ _ B₂₀ B₂ B₁₀ B₁ hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ htail ↦
    ⟨le_rfl, id, rfl, hB₂₀, hB₂₀_u, hB₁₀, hB₁₀_u, fun _ ↦ ⟨hps₂, hps₁⟩,
      hps₂.isNonneg hB₂₀, hps₂.sameSign.isUnitNormalized hB₂₀_u, hps₁.isNonneg hB₁₀,
      hps₁.sameSign.isUnitNormalized hB₁₀_u, hasUnitFirstColBar_of_tail (by omega) htail,
      hasRelMinorPerturb_of_eq hμ0 hμ1 rfl⟩
  | k + 2 => fun r' hkr ρ hρ B₂₀ B₂ B₁₀ B₁ hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ htail ↦ by
    have hk : k + 1 < r' := by omega
    have hB₁_u := hps₁.sameSign.isUnitNormalized hB₁₀_u
    by_cases hm : 0 < m'
    · by_cases h0 : B₁.gBar ⟨k + 1, hk⟩ ⟨0, hm⟩ = 0
      · have h0₀ : B₁₀.gBar ⟨k + 1, hk⟩ ⟨0, hm⟩ = 0 := by rw [← hps₁.gBar_eq]; exact h0
        let p : Fin r' := ⟨k, by omega⟩
        let B₂' := deleteColBDFL p B₂ (ρ.sub 0); let B₁' := deleteRowBDFL p B₁ (ρ.sub 1)
        have hstep : deleteZeroInnerRowsColBDFL (k + 2) r' B₂ B₁ ρ =
            deleteZeroInnerRowsColBDFL (k + 1) (r' - 1) B₂' B₁' (ρ.sub 2) := by
          dsimp only [deleteZeroInnerRowsColBDFL]
          rw [dite_eq_left hm, dite_eq_left hk, ite_eq_left h0]
        have hstep₀ : deleteZeroInnerRowsColBDFL (k + 2) r' B₂₀ B₁₀ RoundEnv.zero =
            deleteZeroInnerRowsColBDFL (k + 1) (r' - 1)
              (deleteColBDFL p B₂₀ RoundEnv.zero) (deleteRowBDFL p B₁₀ RoundEnv.zero)
              RoundEnv.zero := by
          dsimp only [deleteZeroInnerRowsColBDFL]
          rw [dite_eq_left hm, dite_eq_left hk, ite_eq_left h0₀]; simp only [p, RoundEnv.sub_zero]
        have hrow0 : ∀ j : Fin m', B₁.eval p j = 0 := fun j ↦ by
          have hp_eq : p = ⟨(⟨k + 1, hk⟩ : Fin r').val - 1, by omega⟩ := Fin.ext rfl
          rw [hp_eq]
          exact B₁.eval_row_eq_zero_of_gBar_firstCol_eq_zero (by dsimp; omega) (fun _ ↦ h0) j
        obtain ⟨h20_nn, h20_u, h2_ps, h10_nn, h10_u, h1_ps, hpert_step⟩ :=
          innerDelete_twoFactor_step hμ0 hμ1 hρ p hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ (Or.inl hrow0)
        have htail' : ∀ i : Fin (r' - 1), k + 1 ≤ (i : ℕ) → ∀ hm' : 0 < m',
            B₁'.gBar i ⟨0, hm'⟩ = 1 := fun i hik hm' ↦ deleteRowBDFL_firstCol_tail p hμ1 (hρ.sub 1)
          hB₁_u (fun u v hv hu ↦ by rw [show v = ⟨0, hm⟩ from Fin.ext hv]; exact htail u hu hm)
          i ⟨0, hm'⟩ rfl hik
        obtain ⟨ih_le, ih_pos, ih_eq, ih20_nn, ih20_u, ih10_nn, ih10_u, ih_ps, ih2_nn, ih2_u,
            ih1_nn, ih1_u, ih1_bar, ih_pert⟩ := deleteZeroInnerRowsColBDFL_spec hμ0 hμ1 (k + 1)
          (r' - 1) (by omega) (hρ.sub 2) h20_nn h20_u h2_ps h10_nn h10_u h1_ps htail'
        have hcost := scan_cost_le r' _ (n' + m' + 2) (by omega) ih_le
        dsimp only; rw [hstep, hstep₀]
        exact ⟨Nat.le_trans ih_le (Nat.sub_le r' 1), fun _ ↦ ih_pos (by omega), ih_eq, ih20_nn,
          ih20_u, ih10_nn, ih10_u, ih_ps, ih2_nn, ih2_u, ih1_nn, ih1_u, ih1_bar,
          (hpert_step.trans_stepRelBound hμ0 hμ1 ih_pert).mono
            (stepRelBound_mono_left hcost hμ0 hμ1)⟩
      · have h0₀ : B₁₀.gBar ⟨k + 1, hk⟩ ⟨0, hm⟩ ≠ 0 := by rw [← hps₁.gBar_eq]; exact h0
        have hstep : deleteZeroInnerRowsColBDFL (k + 2) r' B₂ B₁ ρ =
            deleteZeroInnerRowsColBDFL (k + 1) r' B₂ B₁ (ρ.sub 2) := by
          dsimp only [deleteZeroInnerRowsColBDFL]
          rw [dite_eq_left hm, dite_eq_left hk, ite_eq_right h0]
        have hstep₀ : deleteZeroInnerRowsColBDFL (k + 2) r' B₂₀ B₁₀ RoundEnv.zero =
            deleteZeroInnerRowsColBDFL (k + 1) r' B₂₀ B₁₀ RoundEnv.zero := by
          dsimp only [deleteZeroInnerRowsColBDFL]
          rw [dite_eq_left hm, dite_eq_left hk, ite_eq_right h0₀, RoundEnv.sub_zero]
        have ih := deleteZeroInnerRowsColBDFL_spec hμ0 hμ1 (k + 1) r' (by omega) (hρ.sub 2)
          hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ (tail_step_row hm hk hB₁_u h0 htail)
        dsimp only; rw [hstep, hstep₀]; exact ih
    · rw [show deleteZeroInnerRowsColBDFL (k + 2) r' B₂ B₁ ρ = ⟨r', B₂, B₁⟩ by
        dsimp only [deleteZeroInnerRowsColBDFL]; rw [dite_eq_right hm]]
      rw [show deleteZeroInnerRowsColBDFL (k + 2) r' B₂₀ B₁₀ RoundEnv.zero = ⟨r', B₂₀, B₁₀⟩ by
        dsimp only [deleteZeroInnerRowsColBDFL]; rw [dite_eq_right hm]]
      exact ⟨le_rfl, id, rfl, hB₂₀, hB₂₀_u, hB₁₀, hB₁₀_u, fun _ ↦ ⟨hps₂, hps₁⟩,
        hps₂.isNonneg hB₂₀, hps₂.sameSign.isUnitNormalized hB₂₀_u, hps₁.isNonneg hB₁₀, hB₁_u,
        (BDRep.hasUnitFirstColBar_def B₁).mpr fun _ j ↦ absurd (by have := j.2; omega) hm,
        hasRelMinorPerturb_of_eq hμ0 hμ1 rfl⟩

/-- Stage singular-value and rank corollary of `deleteZeroInnerRowsColBDFL_spec`. -/
theorem deleteZeroInnerRowsColBDFL_stage_sv {n₀ n_K t n' m' : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p)
    (he : ∀ p, 0 ≤ e p) {k r' : ℕ} (hkr : k ≤ r') {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    {B₂₀ B₂ : BDRep n' r' ℝ} {B₁₀ B₁ : BDRep r' m' ℝ} (hB₂₀ : B₂₀.IsNonneg)
    (hB₂₀_u : B₂₀.IsUnitNormalized) (hps₂ : B₂₀.PosScaled B₂) (hB₁₀ : B₁₀.IsNonneg)
    (hB₁₀_u : B₁₀.IsUnitNormalized) (hps₁ : B₁₀.PosScaled B₁)
    (htail : ∀ i : Fin r', k ≤ (i : ℕ) → ∀ hm : 0 < m', B₁.gBar i ⟨0, hm⟩ = 1) :
    let res := deleteZeroInnerRowsColBDFL k r' B₂ B₁ ρ
    let N_cost := 60 * (r' - res.1) * r' * (n' + m' + 2)
    2 * (N_cost : ℝ) * μ < 1 →
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂.eval * B₁.eval)
    let M_out := deflateStageMatrix n₀ n_K t n' m' htn htm d e (res.2.1.eval * res.2.2.eval)
    M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N_cost μ
      ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) :=
  fun h2Nμ ↦ by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpert⟩ :=
    deleteZeroInnerRowsColBDFL_spec hμ0 hμ1 k r' hkr hρ hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ htail
  exact sv_rank_of_minor_pert hμ0 hμ1 h2Nμ htn htm hd he
    ((B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)).mul
      (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀)))
    hpert

end InnerRowColScanFL

/-! ### 5. Floating-Point Inner Zero-Column/Row Scan Along Row `0` (`j ≥ 2`) of `B₂` -/

section InnerColRowScanFL

/-- Floating-point recursive inner zero-column/row deletion scan along row `0` (`j ≥ 2`) of
`B₂`, deleting column `j - 1` of `B₂` and row `j - 1` of `B₁` while preserving
`HasZeroFirstColSubdiag` on both factors. -/
def deleteZeroInnerColsRowBD2FL {n' m' : ℕ} :
    ℕ → ∀ (r' : ℕ), BDRep n' r' ℝ → BDRep r' m' ℝ → RoundEnv → Σ r1, BDRep n' r1 ℝ × BDRep r1 m' ℝ
  | 0, r', B₂, B₁, _ | 1, r', B₂, B₁, _ | 2, r', B₂, B₁, _ => ⟨r', B₂, B₁⟩
  | k + 3, r', B₂, B₁, ρ =>
    if hn : 0 < n' then if hk : k + 2 < r' then
      if B₂.gBar ⟨0, hn⟩ ⟨k + 2, hk⟩ = 0 then
        let q : Fin r' := ⟨k + 1, by omega⟩
        deleteZeroInnerColsRowBD2FL (k + 2) (r' - 1)
          (deleteColBDFL q B₂ (ρ.sub 0)) (deleteRowBDFL q B₁ (ρ.sub 1)) (ρ.sub 2)
      else deleteZeroInnerColsRowBD2FL (k + 2) r' B₂ B₁ (ρ.sub 2)
    else ⟨r', B₂, B₁⟩ else ⟨r', B₂, B₁⟩

/-- Bounds and positivity preservation for `deleteZeroInnerColsRowBD2FL`. -/
theorem deleteZeroInnerColsRowBD2FL_bounds {n' m' : ℕ} :
    ∀ (k r' : ℕ) (B₂ : BDRep n' r' ℝ) (B₁ : BDRep r' m' ℝ) (ρ : RoundEnv),
      let res := deleteZeroInnerColsRowBD2FL k r' B₂ B₁ ρ; res.1 ≤ r' ∧ (0 < r' → 0 < res.1)
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ => ⟨le_rfl, id⟩
  | k + 3, r', B₂, B₁, ρ => by
    dsimp only [deleteZeroInnerColsRowBD2FL]; split_ifs
    · have ih := deleteZeroInnerColsRowBD2FL_bounds (k + 2) (r' - 1)
        (deleteColBDFL ⟨k + 1, by omega⟩ B₂ (ρ.sub 0))
        (deleteRowBDFL ⟨k + 1, by omega⟩ B₁ (ρ.sub 1)) (ρ.sub 2)
      exact ⟨by omega, fun _ ↦ ih.2 (by omega)⟩
    · exact deleteZeroInnerColsRowBD2FL_bounds (k + 2) r' B₂ B₁ (ρ.sub 2)
    · exact ⟨le_rfl, id⟩
    · exact ⟨le_rfl, id⟩

/-- Full floating-point specification of `deleteZeroInnerColsRowBD2FL`. -/
theorem deleteZeroInnerColsRowBD2FL_spec {n' m' : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∀ (k r' : ℕ), k ≤ r' → ∀ {ρ : RoundEnv}, ρ.BoundedBy μ →
      ∀ {B₂₀ B₂ : BDRep n' r' ℝ} {B₁₀ B₁ : BDRep r' m' ℝ},
      B₂₀.IsNonneg → B₂₀.IsUnitNormalized → B₂₀.PosScaled B₂ → B₂.HasZeroFirstColSubdiag →
      B₁₀.IsNonneg → B₁₀.IsUnitNormalized → B₁₀.PosScaled B₁ → B₁.HasZeroFirstColSubdiag →
      (∀ j : Fin r', k ≤ (j : ℕ) → ∀ hn : 0 < n', B₂.gBar ⟨0, hn⟩ j = 1) →
      let res := deleteZeroInnerColsRowBD2FL k r' B₂ B₁ ρ
      let res₀ := deleteZeroInnerColsRowBD2FL k r' B₂₀ B₁₀ RoundEnv.zero
      let N_cost := 60 * (r' - res.1) * r' * (n' + m' + 2)
      res.1 ≤ r' ∧ (0 < r' → 0 < res.1) ∧ res₀.1 = res.1 ∧
        res₀.2.1.IsNonneg ∧ res₀.2.1.IsUnitNormalized ∧ res₀.2.2.IsNonneg ∧
        res₀.2.2.IsUnitNormalized ∧ (∀ hr1 : res₀.1 = res.1,
          (res₀.2.1.castDim rfl hr1).PosScaled res.2.1 ∧
          (res₀.2.2.castDim hr1 rfl).PosScaled res.2.2) ∧
        res.2.1.IsNonneg ∧ res.2.1.IsUnitNormalized ∧ res.2.1.HasZeroFirstColSubdiag ∧
        res.2.1.HasUnitFirstRowBarFrom 2 ∧
        res.2.2.IsNonneg ∧ res.2.2.IsUnitNormalized ∧ res.2.2.HasZeroFirstColSubdiag ∧
        HasRelMinorPerturb (stepRelBound N_cost μ) (B₂.eval * B₁.eval)
          (res.2.1.eval * res.2.2.eval) := fun k ↦
  match k with
  | 0 | 1 | 2 => fun r' _ ρ _ B₂₀ B₂ B₁₀ B₁ hB₂₀ hB₂₀_u hps₂ hcol₂ hB₁₀ hB₁₀_u hps₁ hcol₁
      htail ↦
    ⟨le_rfl, id, rfl, hB₂₀, hB₂₀_u, hB₁₀, hB₁₀_u, fun _ ↦ ⟨hps₂, hps₁⟩, hps₂.isNonneg hB₂₀,
      hps₂.sameSign.isUnitNormalized hB₂₀_u, hcol₂, hasUnitFirstRowBarFrom_of_tail (by omega) htail,
      hps₁.isNonneg hB₁₀, hps₁.sameSign.isUnitNormalized hB₁₀_u, hcol₁,
      hasRelMinorPerturb_of_eq hμ0 hμ1 rfl⟩
  | k + 3 => fun r' hkr ρ hρ B₂₀ B₂ B₁₀ B₁ hB₂₀ hB₂₀_u hps₂ hcol₂ hB₁₀ hB₁₀_u hps₁ hcol₁
      htail ↦ by
    have hk : k + 2 < r' := by omega
    have hB₂_u := hps₂.sameSign.isUnitNormalized hB₂₀_u
    have hB₁_u := hps₁.sameSign.isUnitNormalized hB₁₀_u
    by_cases hn : 0 < n'
    · by_cases h0 : B₂.gBar ⟨0, hn⟩ ⟨k + 2, hk⟩ = 0
      · have h0₀ : B₂₀.gBar ⟨0, hn⟩ ⟨k + 2, hk⟩ = 0 := by rw [← hps₂.gBar_eq]; exact h0
        let q : Fin r' := ⟨k + 1, by omega⟩
        let B₂' := deleteColBDFL q B₂ (ρ.sub 0); let B₁' := deleteRowBDFL q B₁ (ρ.sub 1)
        have hstep : deleteZeroInnerColsRowBD2FL (k + 3) r' B₂ B₁ ρ =
            deleteZeroInnerColsRowBD2FL (k + 2) (r' - 1) B₂' B₁' (ρ.sub 2) := by
          dsimp only [deleteZeroInnerColsRowBD2FL]
          rw [dite_eq_left hn, dite_eq_left hk, ite_eq_left h0]
        have hstep₀ : deleteZeroInnerColsRowBD2FL (k + 3) r' B₂₀ B₁₀ RoundEnv.zero =
            deleteZeroInnerColsRowBD2FL (k + 2) (r' - 1)
              (deleteColBDFL q B₂₀ RoundEnv.zero) (deleteRowBDFL q B₁₀ RoundEnv.zero)
              RoundEnv.zero := by
          dsimp only [deleteZeroInnerColsRowBD2FL]
          rw [dite_eq_left hn, dite_eq_left hk, ite_eq_left h0₀]; simp only [q, RoundEnv.sub_zero]
        have hcol0 : ∀ i : Fin n', B₂.eval i q = 0 := fun i ↦ by
          have hq_eq : q = ⟨(⟨k + 2, hk⟩ : Fin r').val - 1, by omega⟩ := Fin.ext rfl
          rw [hq_eq]
          exact B₂.eval_col_eq_zero_of_gBar_firstRow_eq_zero (by dsimp; omega) (fun _ ↦ h0) i
        obtain ⟨h20_nn, h20_u, h2_ps, h10_nn, h10_u, h1_ps, hpert_step⟩ :=
          innerDelete_twoFactor_step hμ0 hμ1 hρ q hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ (Or.inr hcol0)
        have hcol₂' := deleteColBDFL_hasZeroFirstColSubdiag (c := q) (by change 1 ≤ k + 1; omega)
          hB₂_u (ρ.sub 0) hcol₂
        have hcol₁' := deleteRowBDFL_hasZeroFirstColSubdiag q hB₁_u (ρ.sub 1) hcol₁
        have htail' : ∀ j : Fin (r' - 1), k + 2 ≤ (j : ℕ) → ∀ hn' : 0 < n',
            B₂'.gBar ⟨0, hn'⟩ j = 1 := fun j hjk hn' ↦ deleteColBDFL_firstRow_tail q hμ1 (hρ.sub 0)
          hB₂_u (fun u v hu hv ↦ by rw [show u = ⟨0, hn⟩ from Fin.ext hu]; exact htail v hv hn)
          ⟨0, hn'⟩ j rfl hjk
        obtain ⟨ih_le, ih_pos, ih_eq, ih20_nn, ih20_u, ih10_nn, ih10_u, ih_ps, ih2_nn, ih2_u,
            ih2_col, ih2_bar, ih1_nn, ih1_u, ih1_col, ih_pert⟩ := deleteZeroInnerColsRowBD2FL_spec
          hμ0 hμ1 (k + 2) (r' - 1) (by omega) (hρ.sub 2) h20_nn h20_u h2_ps hcol₂' h10_nn h10_u
          h1_ps hcol₁' htail'
        have hcost := scan_cost_le r' _ (n' + m' + 2) (by omega) ih_le
        dsimp only; rw [hstep, hstep₀]
        exact ⟨Nat.le_trans ih_le (Nat.sub_le r' 1), fun _ ↦ ih_pos (by omega), ih_eq, ih20_nn,
          ih20_u, ih10_nn, ih10_u, ih_ps, ih2_nn, ih2_u, ih2_col, ih2_bar, ih1_nn, ih1_u, ih1_col,
          (hpert_step.trans_stepRelBound hμ0 hμ1 ih_pert).mono
            (stepRelBound_mono_left hcost hμ0 hμ1)⟩
      · have h0₀ : B₂₀.gBar ⟨0, hn⟩ ⟨k + 2, hk⟩ ≠ 0 := by rw [← hps₂.gBar_eq]; exact h0
        have hstep : deleteZeroInnerColsRowBD2FL (k + 3) r' B₂ B₁ ρ =
            deleteZeroInnerColsRowBD2FL (k + 2) r' B₂ B₁ (ρ.sub 2) := by
          dsimp only [deleteZeroInnerColsRowBD2FL]
          rw [dite_eq_left hn, dite_eq_left hk, ite_eq_right h0]
        have hstep₀ : deleteZeroInnerColsRowBD2FL (k + 3) r' B₂₀ B₁₀ RoundEnv.zero =
            deleteZeroInnerColsRowBD2FL (k + 2) r' B₂₀ B₁₀ RoundEnv.zero := by
          dsimp only [deleteZeroInnerColsRowBD2FL]
          rw [dite_eq_left hn, dite_eq_left hk, ite_eq_right h0₀, RoundEnv.sub_zero]
        have ih := deleteZeroInnerColsRowBD2FL_spec hμ0 hμ1 (k + 2) r' (by omega) (hρ.sub 2)
          hB₂₀ hB₂₀_u hps₂ hcol₂ hB₁₀ hB₁₀_u hps₁ hcol₁ (tail_step_col hn hk hB₂_u h0 htail)
        dsimp only; rw [hstep, hstep₀]; exact ih
    · rw [show deleteZeroInnerColsRowBD2FL (k + 3) r' B₂ B₁ ρ = ⟨r', B₂, B₁⟩ by
        dsimp only [deleteZeroInnerColsRowBD2FL]; rw [dite_eq_right hn]]
      rw [show deleteZeroInnerColsRowBD2FL (k + 3) r' B₂₀ B₁₀ RoundEnv.zero = ⟨r', B₂₀, B₁₀⟩ by
        dsimp only [deleteZeroInnerColsRowBD2FL]; rw [dite_eq_right hn]]
      exact ⟨le_rfl, id, rfl, hB₂₀, hB₂₀_u, hB₁₀, hB₁₀_u, fun _ ↦ ⟨hps₂, hps₁⟩,
        hps₂.isNonneg hB₂₀, hB₂_u, hcol₂,
        (BDRep.hasUnitFirstRowBarFrom_def 2 B₂).mpr fun i _ ↦ absurd (by have := i.2; omega) hn,
        hps₁.isNonneg hB₁₀, hB₁_u, hcol₁, hasRelMinorPerturb_of_eq hμ0 hμ1 rfl⟩

/-- Stage singular-value and rank corollary of `deleteZeroInnerColsRowBD2FL_spec`. -/
theorem deleteZeroInnerColsRowBD2FL_stage_sv {n₀ n_K t n' m' : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p)
    (he : ∀ p, 0 ≤ e p) {k r' : ℕ} (hkr : k ≤ r') {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    {B₂₀ B₂ : BDRep n' r' ℝ} {B₁₀ B₁ : BDRep r' m' ℝ} (hB₂₀ : B₂₀.IsNonneg)
    (hB₂₀_u : B₂₀.IsUnitNormalized) (hps₂ : B₂₀.PosScaled B₂) (hcol₂ : B₂.HasZeroFirstColSubdiag)
    (hB₁₀ : B₁₀.IsNonneg) (hB₁₀_u : B₁₀.IsUnitNormalized) (hps₁ : B₁₀.PosScaled B₁)
    (hcol₁ : B₁.HasZeroFirstColSubdiag)
    (htail : ∀ j : Fin r', k ≤ (j : ℕ) → ∀ hn : 0 < n', B₂.gBar ⟨0, hn⟩ j = 1) :
    let res := deleteZeroInnerColsRowBD2FL k r' B₂ B₁ ρ
    let N_cost := 60 * (r' - res.1) * r' * (n' + m' + 2)
    2 * (N_cost : ℝ) * μ < 1 →
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂.eval * B₁.eval)
    let M_out := deflateStageMatrix n₀ n_K t n' m' htn htm d e (res.2.1.eval * res.2.2.eval)
    M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N_cost μ
      ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) :=
  fun h2Nμ ↦ by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpert⟩ :=
    deleteZeroInnerColsRowBD2FL_spec hμ0 hμ1 k r' hkr hρ hB₂₀ hB₂₀_u hps₂ hcol₂ hB₁₀ hB₁₀_u
      hps₁ hcol₁ htail
  exact sv_rank_of_minor_pert hμ0 hμ1 h2Nμ htn htm hd he
    ((B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)).mul
      (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀)))
    hpert

end InnerColRowScanFL

end
end Papers.arxiv_2510_10502
