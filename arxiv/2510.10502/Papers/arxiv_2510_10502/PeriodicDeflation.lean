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

public import Papers.arxiv_2510_10502.DirectDeflation

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Exact Periodic Deflation (Algorithm 2) and Overall SVD (Algorithm 3)

This module formalizes Section 4.2 exact two-factor and periodic deflation (`twoFactorDeflate`,
`periodicDeflate`, `\label{def1}`–`\label{def3}`, Algorithm 2 `\label{a5}`)
and Section 4.3 overall SVD assembly (`overallSVD`, Algorithm 3 `\label{nbp}`) of Rong Huang and
Jungong Xue, *Exact deflation for accurate SVD computation of nonnegative bidiagonal products of
arbitrary rank* (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.twoFactorDeflate`,
  `Papers.arxiv_2510_10502.twoFactorDeflate_isExactDeflation`: exact two-factor deflation on
  `B₂ : BDRep n₀ r ℝ` and `B₁ : BDRep r n_K ℝ`.
* `Papers.arxiv_2510_10502.minDimCutIndex`, `Papers.arxiv_2510_10502.periodicDeflate`,
  `Papers.arxiv_2510_10502.periodicDeflate_isExactDeflation`: Section 4.2 Algorithm 2 periodic
  deflation at minimum intermediate dimension $r = \min_{0 \le l \le K} n_l$.
* `Papers.arxiv_2510_10502.overallSVD`,
  `Papers.arxiv_2510_10502.overallSVD_isFullSVD`: Section 4.3 Algorithm 3 full SVD assembly.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.2
  (`\label{def1}`, Algorithm 2 `\label{a5}`,
  lines 677–828) and Section 4.3 (Algorithm 3 `\label{nbp}`, lines 835–850).

## Formalization Notes

* In Section 4.2 / Algorithm 2, removing column `0` of the
  active block (when $\bar{a}''_{0, 1} = 0$, $d_{\mathrm{new}} = 0$, or terminating with positive
  active column count while $r' = 0$ or $n' = 0$) requires `chaseZeroCol` to absorb `(t - 1, t)`
  before permuting or terminating (`alg2_unchased_col_perm_counterexample_fin_three`,
  `alg2_trailing_zero_row_coupling_counterexample_fin_two`).
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

section PeriodicDeflation

/-! ### 1. Auxiliary right-orthogonal elimination row/column-0 helper -/

private lemma elimR_rowCol0_iff {n'' m'' : ℕ} (B3 : BDRep (n'' + 1) (m'' + 1) ℝ) :
    ∀ hm3 : 0 < m'' + 1,
      (∀ a : Fin (m'' + 1),
        (rightOrthogElimRowAfterSecondBD B3).2 a ⟨0, hm3⟩ = if (a : ℕ) = 0 then 1 else 0) ∧
      (∀ b : Fin (m'' + 1),
        (rightOrthogElimRowAfterSecondBD B3).2 ⟨0, hm3⟩ b = if (b : ℕ) = 0 then 1 else 0) :=
  fun hm3 ↦
    ⟨fun a ↦ by
      have h := rightOrthogElimRowAfterSecondBD_snd_firstRowCol B3 a ⟨0, hm3⟩ (Or.inr rfl)
      rw [Matrix.one_apply] at h
      by_cases ha : (a : ℕ) = 0
      · rw [ite_eq_left (Fin.ext ha)] at h; rwa [ite_eq_left ha]
      · rw [ite_eq_right (fun e ↦ ha (congrArg Fin.val e))] at h; rwa [ite_eq_right ha],
     fun b ↦ by
      have h := rightOrthogElimRowAfterSecondBD_snd_firstRowCol B3 ⟨0, hm3⟩ b (Or.inl rfl)
      rw [Matrix.one_apply] at h
      by_cases hb : (b : ℕ) = 0
      · rw [ite_eq_left (Fin.ext hb.symm)] at h; rwa [ite_eq_left hb]
      · rw [ite_eq_right (fun e ↦ hb (congrArg Fin.val e).symm)] at h; rwa [ite_eq_right hb]⟩

/-! ### 2. Section 4.2 exact two-factor deflation -/

mutual
private noncomputable def twoFactorDeflateBranch {n₀ n_K : ℕ}
    (t lim n1 r3 m3 : ℕ) (hbound : n1 + r3 + m3 ≤ lim)
    (htn1 : t + n1 ≤ n₀) (htm3 : t + m3 ≤ n_K)
    (B₂ : BDRep n1 r3 ℝ) (B₁ : BDRep r3 m3 ℝ)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d e : Fin t → ℝ) (ht_chase : t + 1 ≤ n_K) : DeflationOutput n₀ n_K :=
  match n1, r3, m3 with
  | 0, _, _ =>
    let chase := chaseZeroCol n_K t ht_chase d e
    ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  | _ + 1, 0, _ =>
    let chase := chaseZeroCol n_K t ht_chase d e
    ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  | _ + 1, _ + 1, 0 =>
    let chase := chaseZeroCol n_K t ht_chase d e
    ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  | n'' + 1, r'' + 1, m'' + 1 =>
    if _h01 : if hm'' : 0 < m'' then B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 else False then
      let chase := chaseZeroCol n_K t ht_chase d e
      let V_del := (V * chase.2.2) *
        embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)
      twoFactorDeflateLoop t (n'' + 1) (r'' + 1) m'' htn1 (by omega)
        B₂ (deleteColBD (0 : Fin (m'' + 1)) B₁) G V_del chase.1 chase.2.1
    else
      let elimR := rightOrthogElimRowAfterSecondBD B₁
      let B₁' := elimR.1
      let V' := V * embedSubblockOrthog htm3 elimR.2
      let d_new := B₂.g 0 0 * B₁'.g 0 0
      if d_new = 0 then
        let chase := chaseZeroCol n_K t ht_chase d e
        let G_next := G * embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ)
        let V_next := (V' * chase.2.2) * embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)
        twoFactorDeflateLoop t n'' r'' m'' (by omega) (by omega)
          B₂.peelTopLeft B₁'.peelTopLeft G_next V_next chase.1 chase.2.1
      else
        let e_new := if hm : 0 < m'' then d_new * B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0
        twoFactorDeflateLoop (t + 1) n'' r'' m'' (by omega) (by omega)
          B₂.peelTopLeft B₁'.peelTopLeft G V' (Fin.snoc d d_new) (Fin.snoc e e_new)
termination_by 3 * lim
decreasing_by
  · exact show 3 * ((n'' + 1) + (r'' + 1) + m'') + 2 < 3 * lim by omega
  · exact show 3 * (n'' + r'' + m'') + 2 < 3 * lim by omega
  · exact show 3 * (n'' + r'' + m'') + 2 < 3 * lim by omega

private noncomputable def twoFactorDeflateMid {n₀ n_K : ℕ}
    (t lim n1 r2 m' : ℕ) (hbound : n1 + r2 + m' ≤ lim)
    (htn1 : t + n1 ≤ n₀) (htm : t + m' ≤ n_K)
    (B₂ : BDRep n1 r2 ℝ) (B₁ : BDRep r2 m' ℝ)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d e : Fin t → ℝ) (ht_chase : t + 1 ≤ n_K) : DeflationOutput n₀ n_K :=
  if hn1 : n1 = 0 then
    let chase := chaseZeroCol n_K t ht_chase d e
    ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  else
    let inner3 := deleteZeroInnerColsRowBD2 r2 r2 le_rfl B₂ B₁
    let r3 := inner3.1
    if hr01 : if hr3 : 2 ≤ r3 then inner3.2.1.gBar ⟨0, Nat.pos_of_ne_zero hn1⟩
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ = 0 else False then
      have hr3_ge2 : 2 ≤ r3 := by by_contra hnot; rw [dite_eq_right hnot] at hr01; exact hr01
      twoFactorDeflateLoop t n1 (r3 - 1) m' htn1 htm
        (deleteColBD (⟨0, by omega⟩ : Fin r3) inner3.2.1)
        (deleteRowBD (⟨0, by omega⟩ : Fin r3) inner3.2.2) G V d e
    else
      let B₂'' := inner3.2.1.zeroFirstRowFrom 1
      let B₁'' := absorbRowElimLeftBD inner3.2.1 inner3.2.2
      let step4 := deleteZeroColsFromFirstRowBD m' m' htm le_rfl B₁'' V
      let htm3 := deleteZeroColsFromFirstRowBD_htm htm le_rfl B₁'' V
      have hm3_le : step4.1 ≤ m' := deleteZeroColsFromFirstRowBD_le m' m' htm le_rfl B₁'' V
      have hr3_le : r3 ≤ r2 := (deleteZeroInnerColsRowBD2_bounds r2 r2 le_rfl B₂ B₁).1
      twoFactorDeflateBranch t lim n1 r3 step4.1 (by omega) htn1 htm3 B₂'' step4.2.1 G step4.2.2
        d e ht_chase
termination_by 3 * lim + 1
decreasing_by
  · have hr3_le : inner3.1 ≤ r2 := (deleteZeroInnerColsRowBD2_bounds r2 r2 le_rfl B₂ B₁).1
    exact show 3 * (n1 + (inner3.1 - 1) + m') + 2 < 3 * lim + 1 by omega
  · exact show 3 * lim < 3 * lim + 1 by omega

private noncomputable def twoFactorDeflateLoop {n₀ n_K : ℕ} :
    ∀ (t n' r' m' : ℕ), t + n' ≤ n₀ → t + m' ≤ n_K →
      BDRep n' r' ℝ → BDRep r' m' ℝ →
      Matrix (Fin n₀) (Fin n₀) ℝ → Matrix (Fin n_K) (Fin n_K) ℝ →
      (Fin t → ℝ) → (Fin t → ℝ) → DeflationOutput n₀ n_K
  | t, 0, _, 0, htn, htm, _, _, G, V, d, e =>
    ⟨t, by omega, by omega, G, V, d, fun p ↦ e ⟨p, by omega⟩⟩
  | t, 0, _, _ + 1, _, htm, _, _, G, V, d, e =>
    let chase := chaseZeroCol n_K t (by omega) d e
    ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  | t, _ + 1, _, 0, htn, htm, _, _, G, V, d, e =>
    ⟨t, by omega, by omega, G, V, d, fun p ↦ e ⟨p, by omega⟩⟩
  | t, _ + 1, 0, _ + 1, htn, htm, _, _, G, V, d, e =>
    let chase := chaseZeroCol n_K t (by omega) d e
    ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  | t, n' + 1, r' + 1, m' + 1, htn, htm, B₂, B₁, G, V, d, e =>
    let inner1 := deleteZeroInnerRowsColBD (r' + 1) (r' + 1) le_rfl B₂ B₁
    let B₁' := inner1.2.2.zeroFirstCol
    let B₂'' := absorbColElimRightBD inner1.2.1 inner1.2.2
    let step2 := deleteZeroRowsFromFirstColBD (n' + 1) (n' + 1) htn le_rfl B₂'' G
    let htn1 := deleteZeroRowsFromFirstColBD_htn htn le_rfl B₂'' G
    have hn1_le : step2.1 ≤ n' + 1 :=
      deleteZeroRowsFromFirstColBD_le (n' + 1) (n' + 1) htn le_rfl B₂'' G
    have hr1_le : inner1.1 ≤ r' + 1 :=
      (deleteZeroInnerRowsColBD_bounds (r' + 1) (r' + 1) le_rfl B₂ B₁).1
    let elimL := leftOrthogElimColBD step2.2.1
    let B₂_1 := elimL.2
    let G2 := step2.2.2 * embedSubblockOrthog htn1 elimL.1
    twoFactorDeflateMid t (n' + 1 + (r' + 1) + (m' + 1)) step2.1 inner1.1 (m' + 1) (by omega)
      htn1 htm B₂_1 B₁' G2 V d e (by omega)
termination_by _ n' r' m' => 3 * (n' + r' + m') + 2
decreasing_by
  exact show 3 * (n' + 1 + (r' + 1) + (m' + 1)) + 1 < 3 * (n' + 1 + (r' + 1) + (m' + 1)) + 2 by
    omega
end

mutual
private lemma twoFactorDeflateBranch_spec {n₀ n_K : ℕ}
    (t lim n1 r3 m3 : ℕ) (hbound : n1 + r3 + m3 ≤ lim)
    (htn1 : t + n1 ≤ n₀) (htm3 : t + m3 ≤ n_K)
    (B₂ : BDRep n1 r3 ℝ) (B₁ : BDRep r3 m3 ℝ)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d e : Fin t → ℝ) (ht_chase : t + 1 ≤ n_K) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ)
    (hu₂ : B₂.IsUnitNormalized) (hnn₂ : B₂.IsNonneg)
    (hcol₂ : B₂.HasZeroFirstColSubdiag) (hrow₂ : 0 < n1 → B₂.HasZeroFirstRowSuperdiagFrom 1)
    (hu₁ : B₁.IsUnitNormalized) (hnn₁ : B₁.IsNonneg)
    (hcol₁ : B₁.HasZeroFirstColSubdiag) (hrow₁ : 0 < r3 → B₁.HasUnitFirstRowBarFrom 2)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hG : G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ)
    (hmat : Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n1 m3 htn1 htm3 d e (B₂.eval * B₁.eval)) :
    (twoFactorDeflateBranch t lim n1 r3 m3 hbound htn1 htm3 B₂ B₁ G V d e
      ht_chase).IsExactDeflation A_init := by
  cases n1 with
  | zero =>
    rw [twoFactorDeflateBranch]
    exact isExactDeflation_chaseDone htn1 htm3 ht_chase hG hV hd he (Or.inl rfl) hmat
  | succ n'' =>
    cases r3 with
    | zero =>
      rw [twoFactorDeflateBranch]
      refine isExactDeflation_chaseZeroTrail htn1 htm3 ht_chase hG hV hd he ?_ hmat
      ext i j; simp [Matrix.mul_apply]
    | succ r'' =>
      cases m3 with
      | zero =>
        rw [twoFactorDeflateBranch]
        exact isExactDeflation_chaseDone htn1 htm3 ht_chase hG hV hd he (Or.inr rfl) hmat
      | succ m'' =>
        rw [twoFactorDeflateBranch]
        by_cases h01 : if hm'' : 0 < m'' then B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 else False
        · rw [dite_eq_left h01]
          have hm'' : 0 < m'' := by by_contra hnot; rw [dite_eq_right hnot] at h01; exact h01
          have hg01 : B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 := by rwa [dite_eq_left hm''] at h01
          have hcol0_zero : ∀ r : Fin (n'' + 1), ∀ _ : 0 < m'' + 1,
              (B₂.eval * B₁.eval) r 0 = 0 := fun r _ ↦ by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun s _ ↦ by
              rw [show (0 : Fin (m'' + 1)) =
                  ⟨(⟨1, Nat.succ_lt_succ hm''⟩ : Fin (m'' + 1)).val - 1, by omega⟩ from Fin.ext rfl,
                B₁.eval_col_eq_zero_of_gBar_firstRow_eq_zero (k := ⟨1, Nat.succ_lt_succ hm''⟩)
                  le_rfl (fun _ ↦ hg01) s, mul_zero]
          have hchase := chaseZeroCol_spec (n' := n'' + 1) (m' := m'' + 1)
            htn1 htm3 ht_chase d e (B₂.eval * B₁.eval) hd he hcol0_zero
          rcases hc_eq : chaseZeroCol n_K t ht_chase d e with ⟨d', e', R_chase⟩
          rw [hc_eq] at hchase
          rcases hchase with ⟨hR_orth, hd', he', he'_last, _, hmul_chase, _⟩
          let B₁_del := deleteColBD (0 : Fin (m'' + 1)) B₁
          let V_del := (V * R_chase) * embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)
          have hV_del : V_del ∈ Matrix.orthogonalGroup (Fin n_K) ℝ :=
            Submonoid.mul_mem _ (Submonoid.mul_mem _ hV hR_orth)
              (embedSubblockOrthog_mem_orthogonalGroup _ (cycleToEndPerm_mem_orthogonalGroup _ _))
          have hmat_del : Gᵀ * A_init * V_del =
              deflateStageMatrix n₀ n_K t (n'' + 1) m'' htn1 (by omega) d' e'
                (B₂.eval * B₁_del.eval) := by
            have hcol0_ev : ∀ r : Fin (n'' + 1), (B₂.eval * B₁.eval) r 0 = 0 :=
              fun r ↦ hcol0_zero r (Nat.succ_pos m'')
            calc Gᵀ * A_init * V_del
                = ((Gᵀ * A_init * V) * R_chase) *
                    embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ) := by
                  dsimp [V_del]; simp only [Matrix.mul_assoc]
              _ = deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d' e'
                    (B₂.eval * B₁.eval) *
                    embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ) := by
                  rw [hmat, hmul_chase]
              _ = deflateStageMatrix n₀ n_K t (n'' + 1) ((m'' + 1) - 1) htn1 (by omega) d' e'
                    (deleteCol (0 : Fin (m'' + 1)) (B₂.eval * B₁.eval)) :=
                  deflateStageMatrix_cycleZeroCol_shrink htn1 htm3 (0 : Fin (m'' + 1)) d' e'
                    (B₂.eval * B₁.eval) hcol0_ev (Or.inr he'_last)
              _ = deflateStageMatrix n₀ n_K t (n'' + 1) m'' htn1 (by omega) d' e'
                    (B₂.eval * B₁_del.eval) := by
                  rw [deleteColBD_eval (0 : Fin (m'' + 1)) hnn₁, ← mul_rectColDel,
                    ← mul_rectColDel, Matrix.mul_assoc]; rfl
          dsimp only
          exact twoFactorDeflateLoop_spec t (n'' + 1) (r'' + 1) m'' htn1 (by omega) B₂ B₁_del
            G V_del d' e' A_init hu₂ hnn₂ (deleteColBD_isUnitNormalized _ hu₁)
            (deleteColBD_isNonneg _ hnn₁) hd' he' (fun ht _ ↦ he'_last ht) hG hV_del hmat_del
        · rw [dite_eq_right h01]
          have hrow₁' := hrow₁ (Nat.succ_pos r'')
          have hbar1₁ : B₁.HasUnitFirstRowBarFrom 1 := by
            rw [BDRep.hasUnitFirstRowBarFrom_def]; intro i j hi hj
            rcases eq_or_lt_of_le hj with h1 | h2
            · have hm'' : 0 < m'' := by have := j.2; omega
              have hne : B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ ≠ 0 := fun hz ↦
                h01 (by rw [dite_eq_left hm'']; exact hz)
              rw [show i = 0 from Fin.ext hi,
                show j = ⟨1, Nat.succ_lt_succ hm''⟩ from Fin.ext h1.symm]
              exact (hu₁ 0 ⟨1, Nat.succ_lt_succ hm''⟩ (by dsimp; omega)).resolve_left hne
            · exact (BDRep.hasUnitFirstRowBarFrom_def 2 B₁).mp hrow₁' i j hi h2
          let elimR := rightOrthogElimRowAfterSecondBD B₁
          let B₁' := elimR.1
          let V' := V * embedSubblockOrthog htm3 elimR.2
          have hu₁' : B₁'.IsUnitNormalized :=
            rightOrthogElimRowAfterSecondBD_fst_isUnitNormalized hu₁
          have hnn₁' : B₁'.IsNonneg := rightOrthogElimRowAfterSecondBD_fst_isNonneg hnn₁
          have hcol₁' : B₁'.HasZeroFirstColSubdiag :=
            rightOrthogElimRowAfterSecondBD_fst_hasZeroFirstColSubdiag hcol₁
          have hsup₁ := rightOrthogElimRowAfterSecondBD_fst_firstRow_superdiag hbar1₁
          have hrow2₁' : B₁'.HasZeroFirstRowSuperdiagFrom 2 := hsup₁.1
          have hbar1₁' : ∀ hm : 0 < m'', B₁'.gBar 0 ⟨1, Nat.succ_lt_succ hm⟩ = 1 := fun hm ↦
            (BDRep.hasUnitFirstRowBarFrom_def 1 B₁').mp hsup₁.2 0 ⟨1, Nat.succ_lt_succ hm⟩
              rfl le_rfl
          have hV' : V' ∈ Matrix.orthogonalGroup (Fin n_K) ℝ :=
            Submonoid.mul_mem _ hV
              (embedSubblockOrthog_mem_orthogonalGroup htm3
                (rightOrthogElimRowAfterSecondBD_snd_mem_orthogonalGroup B₁))
          have hmat' : Gᵀ * A_init * V' =
              deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e
                (B₂.eval * B₁'.eval) := by
            calc Gᵀ * A_init * V'
                = (Gᵀ * A_init * V) * embedSubblockOrthog htm3 elimR.2 := by
                  dsimp [V']; simp only [Matrix.mul_assoc]
              _ = deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e
                    ((B₂.eval * B₁.eval) * elimR.2) := by
                  rw [hmat]
                  exact deflateStageMatrix_mul_embedSubblockOrthog_right htn1 htm3 d e
                    (B₂.eval * B₁.eval) _ (Or.inl (elimR_rowCol0_iff B₁))
              _ = deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e
                    (B₂.eval * B₁'.eval) := by
                  rw [Matrix.mul_assoc, rightOrthogElimRowAfterSecondBD_fst_eval hnn₁ hbar1₁]
          have hpeel := twoFactor_peelTopLeft_eval B₂ B₁' hcol₂ (hrow₂ (Nat.succ_pos n''))
            hcol₁' hrow2₁' hbar1₁'
          let d_new := B₂.g 0 0 * B₁'.g 0 0
          dsimp only
          by_cases hd0 : d_new = 0
          · rw [ite_eq_left hd0]
            have hchase := chaseZeroCol_spec (n' := n'' + 1) (m' := m'' + 1)
              htn1 htm3 ht_chase d e (B₂.eval * B₁'.eval) hd he (fun r hm_pos ↦ by
                have hb_eq : (B₂.eval * B₁'.eval) r ⟨0, hm_pos⟩ =
                    (padOneTopLeft (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) *
                      elemUpp (m'' + 1) 0 d_new
                        (if hm : 0 < m'' then d_new * B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0)) r
                      ⟨0, hm_pos⟩ := by rw [← hpeel]
                rw [hb_eq, hd0]; simp only [zero_mul, dite_eq_ite, ite_self]
                exact (padOneTopLeft_mul_elemUpp_zero_col0 _).1 r)
            rcases hc_eq : chaseZeroCol n_K t ht_chase d e with ⟨d', e', R_chase⟩
            rw [hc_eq] at hchase
            rcases hchase with ⟨hR_orth, hd', he', he'_last, _, hmul_chase, _⟩
            have hG_next : G * embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ) ∈
                Matrix.orthogonalGroup (Fin n₀) ℝ :=
              Submonoid.mul_mem _ hG
                (embedSubblockOrthog_mem_orthogonalGroup _ (cycleToEndPerm_mem_orthogonalGroup _ _))
            have hV_next : (V' * R_chase) *
                embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ) ∈
                Matrix.orthogonalGroup (Fin n_K) ℝ :=
              Submonoid.mul_mem _ (Submonoid.mul_mem _ hV' hR_orth)
                (embedSubblockOrthog_mem_orthogonalGroup _ (cycleToEndPerm_mem_orthogonalGroup _ _))
            have hpeel0 : B₂.eval * B₁'.eval =
                padOneTopLeft (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) *
                  elemUpp (m'' + 1) 0 (0 : ℝ) (0 : ℝ) := by simpa [d_new, hd0] using hpeel
            have hmat_next :
                (G * embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ))ᵀ * A_init *
                    ((V' * R_chase) * embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)) =
                  deflateStageMatrix n₀ n_K t n'' m'' (by omega) (by omega) d' e'
                    (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) := by
              calc _ = (embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ))ᵀ *
                      ((Gᵀ * A_init * (V' * R_chase)) *
                        embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)) := by
                    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
                _ = (embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ))ᵀ *
                      (deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d' e'
                        (B₂.eval * B₁'.eval) *
                        embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)) := by
                    rw [← Matrix.mul_assoc (Gᵀ * A_init) V' R_chase, hmat', hmul_chase]
                _ = deflateStageMatrix n₀ n_K t n'' m'' (by omega) (by omega) d' e'
                      (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) := by
                    rw [hpeel0]
                    exact deflateStageMatrix_peel_zero_diag htn1 htm3 d' e' _ he'_last
            dsimp only
            exact twoFactorDeflateLoop_spec t n'' r'' m'' (by omega) (by omega)
              B₂.peelTopLeft B₁'.peelTopLeft _ _ d' e' A_init
              (B₂.peelTopLeft_isUnitNormalized hu₂) (B₂.peelTopLeft_isNonneg hnn₂)
              (B₁'.peelTopLeft_isUnitNormalized hu₁') (B₁'.peelTopLeft_isNonneg hnn₁')
              hd' he' (fun ht _ ↦ he'_last ht) hG_next hV_next hmat_next
          · rw [ite_eq_right hd0]
            have hd_pos : 0 < d_new :=
              lt_of_le_of_ne (mul_nonneg (hnn₂.2 0 0) (hnn₁'.2 0 0)) (Ne.symm hd0)
            let e_new := if hm : 0 < m'' then d_new * B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0
            have he_nn : 0 ≤ e_new := by
              dsimp only [e_new]; split_ifs
              · exact mul_nonneg hd_pos.le (hnn₁'.2 _ _)
              · exact le_rfl
            have hpeel_blk : B₂.eval * B₁'.eval =
                blockOneSum (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) *
                  elemUpp (m'' + 1) 0 d_new e_new := by
              rw [← padOneTopLeft_eq_blockOneSum]; exact hpeel
            have he_last_eq : (if 0 < m'' then e_new else 0) = e_new := by
              dsimp only [e_new]; split_ifs <;> rfl
            have hmat_next :
                Gᵀ * A_init * V' =
                  deflateStageMatrix n₀ n_K (t + 1) n'' m'' (by omega) (by omega)
                    (Fin.snoc d d_new) (Fin.snoc e e_new)
                    (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) := by
              rw [hmat', ← he_last_eq]
              exact deflateStageMatrix_advance htn1 htm3 d e _ d_new e_new _ hpeel_blk
            exact twoFactorDeflateLoop_spec (t + 1) n'' r'' m'' (by omega) (by omega)
              B₂.peelTopLeft B₁'.peelTopLeft G V' (Fin.snoc d d_new) (Fin.snoc e e_new) A_init
              (B₂.peelTopLeft_isUnitNormalized hu₂) (B₂.peelTopLeft_isNonneg hnn₂)
              (B₁'.peelTopLeft_isUnitNormalized hu₁') (B₁'.peelTopLeft_isNonneg hnn₁')
              (fun p ↦ Fin.lastCases (by simpa using hd_pos) (fun q ↦ by simpa using hd q) p)
              (fun p ↦ Fin.lastCases (by simpa using he_nn) (fun q ↦ by simpa using he q) p)
              (fun _ hm0 ↦ by
                have hfin : (⟨(t + 1) - 1, (by omega : (t + 1) - 1 < t + 1)⟩ : Fin (t + 1)) =
                    Fin.last t := Fin.ext (by simp)
                rw [hfin, Fin.snoc_last]; dsimp only [e_new]; exact dite_eq_right (by omega))
              hG hV' hmat_next
termination_by 3 * lim
decreasing_by
  · exact show 3 * ((n'' + 1) + (r'' + 1) + m'') + 2 < 3 * lim by omega
  · exact show 3 * (n'' + r'' + m'') + 2 < 3 * lim by omega
  · exact show 3 * (n'' + r'' + m'') + 2 < 3 * lim by omega

private lemma twoFactorDeflateMid_spec {n₀ n_K : ℕ}
    (t lim n1 r2 m' : ℕ) (hbound : n1 + r2 + m' ≤ lim)
    (htn1 : t + n1 ≤ n₀) (htm : t + m' ≤ n_K) (hr2_pos : 0 < r2)
    (B₂ : BDRep n1 r2 ℝ) (B₁ : BDRep r2 m' ℝ)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d e : Fin t → ℝ) (ht_chase : t + 1 ≤ n_K) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ)
    (hu₂ : B₂.IsUnitNormalized) (hnn₂ : B₂.IsNonneg) (hcol₂ : B₂.HasZeroFirstColSubdiag)
    (hu₁ : B₁.IsUnitNormalized) (hnn₁ : B₁.IsNonneg) (hcol₁ : B₁.HasZeroFirstColSubdiag)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hterm : ∀ ht : 0 < t, m' = 0 → e ⟨t - 1, by omega⟩ = 0)
    (hG : G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ)
    (hmat : Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e (B₂.eval * B₁.eval)) :
    (twoFactorDeflateMid t lim n1 r2 m' hbound htn1 htm B₂ B₁ G V d e ht_chase).IsExactDeflation
      A_init := by
  rw [twoFactorDeflateMid]
  by_cases hn1 : n1 = 0
  · rw [dite_eq_left hn1]; subst hn1
    exact isExactDeflation_chaseDone htn1 htm ht_chase hG hV hd he (Or.inl rfl) hmat
  · rw [dite_eq_right hn1]
    have hspec3 := deleteZeroInnerColsRowBD2_spec r2 r2 le_rfl B₂ B₁ hu₂ hnn₂ hcol₂ hu₁ hnn₁ hcol₁
      (fun _ j hj ↦ by exfalso; have := j.2; omega)
    have hbd3 := deleteZeroInnerColsRowBD2_bounds r2 r2 le_rfl B₂ B₁
    set inner3 := deleteZeroInnerColsRowBD2 r2 r2 le_rfl B₂ B₁
    rcases hspec3 with ⟨hu₂', hnn₂', hcol₂', hrow₂', hu₁', hnn₁', hcol₁', hev3⟩
    have hr3_pos : 0 < inner3.1 := hbd3.2 hr2_pos
    have hr3_le : inner3.1 ≤ r2 := hbd3.1
    by_cases hr01 : if hr3 : 2 ≤ inner3.1 then inner3.2.1.gBar ⟨0, Nat.pos_of_ne_zero hn1⟩
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ = 0 else False
    · rw [dite_eq_left hr01]
      have hr3 : 2 ≤ inner3.1 := by by_contra hnot; rw [dite_eq_right hnot] at hr01; exact hr01
      have hg01 : inner3.2.1.gBar ⟨0, Nat.pos_of_ne_zero hn1⟩
          ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ = 0 := by rwa [dite_eq_left hr3] at hr01
      let idx0 : Fin inner3.1 := ⟨0, by omega⟩
      have hcol0 : ∀ i : Fin n1, inner3.2.1.eval i idx0 = 0 := fun i ↦
        inner3.2.1.eval_col_eq_zero_of_gBar_firstRow_eq_zero
          (k := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩) le_rfl (fun _ ↦ hg01) i
      have hmat_del : Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e
          ((deleteColBD idx0 inner3.2.1).eval *
            (deleteRowBD idx0 inner3.2.2).eval) := by
        rw [hmat, ← hev3, deleteColBD_eval _ hnn₂', deleteRowBD_eval _ hnn₁',
          innerProduct_deleteCol_deleteRow_eq _ _ idx0 (Or.inr hcol0)]
      exact twoFactorDeflateLoop_spec t n1 (inner3.1 - 1) m' htn1 htm _ _ G V d e A_init
        (deleteColBD_isUnitNormalized _ hu₂') (deleteColBD_isNonneg _ hnn₂')
        (deleteRowBD_isUnitNormalized _ hu₁') (deleteRowBD_isNonneg _ hnn₁')
        hd he hterm hG hV hmat_del
    · rw [dite_eq_right hr01]
      have hbar1₂ : inner3.2.1.HasUnitFirstRowBarFrom 1 := by
        rw [BDRep.hasUnitFirstRowBarFrom_def]; intro i j hi hj
        rcases eq_or_lt_of_le hj with h1 | h2
        · have hr3 : 2 ≤ inner3.1 := by have := j.2; omega
          have hne : inner3.2.1.gBar ⟨0, Nat.pos_of_ne_zero hn1⟩
              ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ ≠ 0 := fun hz ↦
            hr01 (by rw [dite_eq_left hr3]; exact hz)
          rw [show i = ⟨0, Nat.pos_of_ne_zero hn1⟩ from Fin.ext hi,
            show j = ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ from Fin.ext h1.symm]
          exact (hu₂' _ _ (by dsimp; omega)).resolve_left hne
        · exact (BDRep.hasUnitFirstRowBarFrom_def 2 _).mp
            (hrow₂' (Nat.pos_of_ne_zero hn1)) i j hi h2
      let B₂'' := inner3.2.1.zeroFirstRowFrom 1
      let B₁'' := absorbRowElimLeftBD inner3.2.1 inner3.2.2
      have hB''_ev : B₂''.eval * B₁''.eval = B₂.eval * B₁.eval :=
        (zeroFirstRowFrom_mul_absorbRowElimLeftBD_eval hnn₂' hbar1₂ hnn₁').trans hev3
      have hmat_mid : Gᵀ * A_init * V =
          deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e (B₂''.eval * B₁''.eval) := by
        rwa [hB''_ev]
      have hspec4 := deleteZeroColsFromFirstRowBD_twoFactor_spec m' m' htn1 htm le_rfl B₂'' B₁'' V
        d e A_init G (absorbRowElimLeftBD_isUnitNormalized _ hu₁')
        (absorbRowElimLeftBD_isNonneg hnn₂' hnn₁')
        (absorbRowElimLeftBD_hasZeroFirstColSubdiag _ hcol₁')
        (fun _ j hj ↦ by exfalso; have := j.2; omega) hV hmat_mid
      rcases hspec4 with ⟨hu₁4, hnn₁4, hcol₁4, hrow₁4, hV4, hmat4⟩
      set step4 := deleteZeroColsFromFirstRowBD m' m' htm le_rfl B₁'' V
      set htm3 := deleteZeroColsFromFirstRowBD_htm htm le_rfl B₁'' V
      have hm3_le : step4.1 ≤ m' := deleteZeroColsFromFirstRowBD_le m' m' htm le_rfl B₁'' V
      exact twoFactorDeflateBranch_spec t lim n1 inner3.1 step4.1 (by omega) htn1 htm3
        B₂'' step4.2.1 G step4.2.2 d e ht_chase A_init
        (inner3.2.1.zeroFirstRowFrom_isUnitNormalized 1 hu₂')
        (inner3.2.1.zeroFirstRowFrom_isNonneg 1 hnn₂')
        (inner3.2.1.zeroFirstRowFrom_hasZeroFirstColSubdiag 1 hcol₂')
        (fun _ ↦ inner3.2.1.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom 1 hbar1₂)
        hu₁4 hnn₁4 hcol₁4 hrow₁4 hd he hG hV4 (hmat4 htm3)
termination_by 3 * lim + 1
decreasing_by
  · exact show 3 * (n1 + (inner3.1 - 1) + m') + 2 < 3 * lim + 1 by omega
  · exact show 3 * lim < 3 * lim + 1 by omega

private lemma twoFactorDeflateLoop_spec {n₀ n_K : ℕ} :
    ∀ (t n' r' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
      (B₂ : BDRep n' r' ℝ) (B₁ : BDRep r' m' ℝ)
      (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
      (d e : Fin t → ℝ) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ),
      B₂.IsUnitNormalized → B₂.IsNonneg → B₁.IsUnitNormalized → B₁.IsNonneg →
      (∀ p, 0 < d p) → (∀ p, 0 ≤ e p) →
      (∀ ht : 0 < t, m' = 0 → e ⟨t - 1, by omega⟩ = 0) →
      G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ → V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ →
      Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂.eval * B₁.eval) →
      (twoFactorDeflateLoop t n' r' m' htn htm B₂ B₁ G V d e).IsExactDeflation A_init
  | t, 0, _, 0, htn, htm, _, _, G, V, d, e, A_init, _, _, _, _, hd, he, hterm, hG, hV, hmat => by
    rw [twoFactorDeflateLoop]
    exact isExactDeflation_of_done htn htm hG hV hd he (Or.inl rfl) (fun ht ↦ hterm ht rfl) hmat
  | t, 0, _, _ + 1, htn, htm, _, _, G, V, d, e, A_init, _, _, _, _, hd, he, _, hG, hV, hmat => by
    rw [twoFactorDeflateLoop]
    exact isExactDeflation_chaseDone htn htm (by omega) hG hV hd he (Or.inl rfl) hmat
  | t, _ + 1, _, 0, htn, htm, _, _, G, V, d, e, A_init, _, _, _, _,
      hd, he, hterm, hG, hV, hmat => by
    rw [twoFactorDeflateLoop]
    exact isExactDeflation_of_done htn htm hG hV hd he (Or.inr rfl) (fun ht ↦ hterm ht rfl) hmat
  | t, n' + 1, 0, m' + 1, htn, htm, B₂, B₁, G, V, d, e, A_init, _, _, _, _,
      hd, he, _, hG, hV, hmat => by
    rw [twoFactorDeflateLoop]
    refine isExactDeflation_chaseZeroTrail htn htm (by omega) hG hV hd he ?_ hmat
    ext i j; simp [Matrix.mul_apply]
  | t, n' + 1, r' + 1, m' + 1, htn, htm, B₂, B₁, G, V, d, e, A_init,
      hu₂, hnn₂, hu₁, hnn₁, hd, he, _, hG, hV, hmat => by
    rw [twoFactorDeflateLoop]
    have hspec1 := deleteZeroInnerRowsColBD_spec (r' + 1) (r' + 1) le_rfl B₂ B₁
      hu₂ hnn₂ hu₁ hnn₁ (fun _ i hi ↦ by exfalso; have := i.2; omega)
    have hbd1 := deleteZeroInnerRowsColBD_bounds (r' + 1) (r' + 1) le_rfl B₂ B₁
    set inner1 := deleteZeroInnerRowsColBD (r' + 1) (r' + 1) le_rfl B₂ B₁
    rcases hspec1 with ⟨hu₂1, hnn₂1, hu₁1, hnn₁1, hbar₁1, hev1⟩
    have hr1_pos : 0 < inner1.1 := hbd1.2 (Nat.succ_pos r')
    have hr1_le : inner1.1 ≤ r' + 1 := hbd1.1
    let B₁' := inner1.2.2.zeroFirstCol
    let B₂'' := absorbColElimRightBD inner1.2.1 inner1.2.2
    have hB'_ev : B₂''.eval * B₁'.eval = B₂.eval * B₁.eval :=
      (absorbColElimRightBD_mul_zeroFirstCol_eval hnn₂1 hnn₁1
        (hbar₁1 (Nat.succ_pos m'))).trans hev1
    have hmat1 : Gᵀ * A_init * V =
        deflateStageMatrix n₀ n_K t (n' + 1) (m' + 1) htn htm d e (B₂''.eval * B₁'.eval) := by
      rwa [hB'_ev]
    have hspec2 := deleteZeroRowsFromFirstColBD_twoFactor_spec (n' + 1) (n' + 1) htn htm le_rfl
      B₂'' B₁' G d e A_init V (absorbColElimRightBD_isUnitNormalized hu₂1 _)
      (absorbColElimRightBD_isNonneg hnn₂1 hnn₁1)
      (fun _ i hi ↦ by exfalso; have := i.2; omega) hG hmat1
    rcases hspec2 with ⟨hu₂2, hnn₂2, hbar₂2, hG2, hmat2⟩
    set step2 := deleteZeroRowsFromFirstColBD (n' + 1) (n' + 1) htn le_rfl B₂'' G
    set htn1 := deleteZeroRowsFromFirstColBD_htn htn le_rfl B₂'' G
    have hn1_le : step2.1 ≤ n' + 1 :=
      deleteZeroRowsFromFirstColBD_le (n' + 1) (n' + 1) htn le_rfl B₂'' G
    let elimL := leftOrthogElimColBD step2.2.1
    let B₂_1 := elimL.2
    let G2 := step2.2.2 * embedSubblockOrthog htn1 elimL.1
    have hG2' : G2 ∈ Matrix.orthogonalGroup (Fin n₀) ℝ :=
      Submonoid.mul_mem _ hG2
        (embedSubblockOrthog_mem_orthogonalGroup htn1
          (leftOrthogElimColBD_fst_mem_orthogonalGroup step2.2.1))
    have hmat_l : G2ᵀ * A_init * V =
        deflateStageMatrix n₀ n_K t step2.1 (m' + 1) htn1 htm d e (B₂_1.eval * B₁'.eval) := by
      calc G2ᵀ * A_init * V
          = (embedSubblockOrthog htn1 elimL.1)ᵀ * (step2.2.2ᵀ * A_init * V) := by
            dsimp [G2]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = deflateStageMatrix n₀ n_K t step2.1 (m' + 1) htn1 htm d e
              (elimL.1ᵀ * (step2.2.1.eval * B₁'.eval)) := by
            rw [hmat2 htn1, mul_embedSubblockOrthog_transpose_left]
        _ = deflateStageMatrix n₀ n_K t step2.1 (m' + 1) htn1 htm d e (B₂_1.eval * B₁'.eval) := by
            rw [← Matrix.mul_assoc, leftOrthogElimColBD_snd_eval hnn₂2 (hbar₂2 hr1_pos)]
    exact twoFactorDeflateMid_spec t (n' + 1 + (r' + 1) + (m' + 1)) step2.1 inner1.1 (m' + 1)
      (by omega) htn1 htm hr1_pos B₂_1 B₁' G2 V d e (by omega) A_init
      (leftOrthogElimColBD_snd_isUnitNormalized hu₂2) (leftOrthogElimColBD_snd_isNonneg hnn₂2)
      (leftOrthogElimColBD_snd_hasZeroFirstColSubdiag (hbar₂2 hr1_pos))
      (inner1.2.2.zeroFirstCol_isUnitNormalized hu₁1) (inner1.2.2.zeroFirstCol_isNonneg hnn₁1)
      (inner1.2.2.zeroFirstCol_hasZeroFirstColSubdiag (hbar₁1 (Nat.succ_pos m')))
      hd he (fun _ hm0 ↦ False.elim (Nat.succ_ne_zero m' hm0)) hG2' hV hmat_l
termination_by _ n' r' m' => 3 * (n' + r' + m') + 2
decreasing_by
  exact show 3 * (n' + 1 + (r' + 1) + (m' + 1)) + 1 < 3 * (n' + 1 + (r' + 1) + (m' + 1)) + 2 by
    omega
end

/-- **Section 4.2 Exact Two-Factor Deflation (`twoFactorDeflate`).** Given unit-normalized
nonnegative condensed representations `B₂ : BDRep n₀ r ℝ` and `B₁ : BDRep r n_K ℝ`, computes
orthogonal `G ∈ O(n₀)`, `V ∈ O(n_K)`, and full-rank positive-diagonal nonnegative upper bidiagonal
core `barB = Matrix.upperBidiag d e` of `B₂.eval * B₁.eval`. -/
noncomputable def twoFactorDeflate {n₀ r n_K : ℕ} (B₂ : BDRep n₀ r ℝ) (B₁ : BDRep r n_K ℝ) :
    DeflationOutput n₀ n_K :=
  twoFactorDeflateLoop 0 n₀ r n_K (by omega) (by omega) B₂ B₁ 1 1 Fin.elim0 Fin.elim0

/-- **Correctness of `twoFactorDeflate`.** Whenever `B₂` and `B₁` are unit-normalized and
nonnegative, `twoFactorDeflate B₂ B₁` satisfies `IsExactDeflation (B₂.eval * B₁.eval)`. -/
theorem twoFactorDeflate_isExactDeflation {n₀ r n_K : ℕ}
    {B₂ : BDRep n₀ r ℝ} {B₁ : BDRep r n_K ℝ}
    (hu₂ : B₂.IsUnitNormalized) (hnn₂ : B₂.IsNonneg)
    (hu₁ : B₁.IsUnitNormalized) (hnn₁ : B₁.IsNonneg) :
    (twoFactorDeflate B₂ B₁).IsExactDeflation (B₂.eval * B₁.eval) :=
  twoFactorDeflateLoop_spec 0 n₀ r n_K (by omega) (by omega) B₂ B₁ 1 1 Fin.elim0 Fin.elim0
    (B₂.eval * B₁.eval) hu₂ hnn₂ hu₁ hnn₁ (fun p ↦ Fin.elim0 p) (fun p ↦ Fin.elim0 p)
    (fun ht _ ↦ False.elim (Nat.not_lt_zero 0 ht))
    (OneMemClass.one_mem _) (OneMemClass.one_mem _)
    (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, deflateStageMatrix_zero])

/-! ### 3. Algorithm 2 periodic deflation and Algorithm 3 overall SVD -/

/-- Minimum-dimension cut index $T \in \{0, \dots, K\}$ achieving `dims T ≤ dims l` for all
`l ≤ K` (`minDimCutIndex`). -/
def minDimCutIndex (dims : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 =>
    let T := minDimCutIndex dims K
    if dims (K + 1) < dims T then K + 1 else T

/-- Bound and minimality properties of `minDimCutIndex`. -/
theorem minDimCutIndex_spec (dims : ℕ → ℕ) :
    ∀ K : ℕ, minDimCutIndex dims K ≤ K ∧ ∀ l ≤ K, dims (minDimCutIndex dims K) ≤ dims l
  | 0 => ⟨le_rfl, fun l hl ↦ by simp [Nat.eq_zero_of_le_zero hl, minDimCutIndex]⟩
  | K + 1 => by
    obtain ⟨hTK, hmin⟩ := minDimCutIndex_spec dims K
    dsimp only [minDimCutIndex]; split_ifs with hlt
    · refine ⟨le_rfl, fun l hl ↦ ?_⟩
      rcases eq_or_lt_of_le hl with rfl | hltK
      · exact le_rfl
      · exact le_of_lt (lt_of_lt_of_le hlt (hmin l (Nat.lt_succ_iff.mp hltK)))
    · refine ⟨Nat.le_succ_of_le hTK, fun l hl ↦ ?_⟩
      rcases eq_or_lt_of_le hl with rfl | hltK
      · exact Nat.le_of_not_lt hlt
      · exact hmin l (Nat.lt_succ_iff.mp hltK)

/-- **Section 4.2 & Algorithm 2 Exact Periodic Deflation (`periodicDeflate`).** Splits `P` at the
minimum-dimension index `T = minDimCutIndex dims K`, dispatches to `directDeflate` when `T = 0`
or `T = K`, and runs `twoFactorDeflate` on `(P.leftSplitBDRep T, P.rightSplitBDRep T _)`
when `0 < T < K`. -/
noncomputable def periodicDeflate {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) :
    DeflationOutput (dims 0) (dims K) :=
  let T := minDimCutIndex dims K
  if T = 0 then
    (P.rightSplitBDRep 0 (Nat.zero_le K)) |> directDeflate
  else if T = K then
    directDeflate (P.leftSplitBDRep K)
  else
    twoFactorDeflate (P.leftSplitBDRep T)
      (P.rightSplitBDRep T (minDimCutIndex_spec dims K).1)

/-- **Correctness of Section 4.2 & Algorithm 2 `periodicDeflate`.** Whenever `P.IsNonneg`,
`periodicDeflate P` satisfies `IsExactDeflation P.eval`. -/
theorem periodicDeflate_isExactDeflation {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    (hP : P.IsNonneg) : (periodicDeflate P).IsExactDeflation P.eval := by
  dsimp only [periodicDeflate]
  set T := minDimCutIndex dims K
  have hT_le : T ≤ K := (minDimCutIndex_spec dims K).1
  split_ifs with hT0 hTK
  · have hsplit := P.eval_eq_leftSplit_mul_rightSplit (Nat.zero_le K)
    have hL0 : P.leftSplit 0 = 1 := BidiagProd.leftSplit_zero P
    rw [hsplit, hL0, Matrix.one_mul, ← P.rightSplitBDRep_eval (Nat.zero_le K) hP]
    exact directDeflate_isExactDeflation (P.rightSplitBDRep_isUnitNormalized 0 (Nat.zero_le K))
      (P.rightSplitBDRep_isNonneg (Nat.zero_le K) hP)
  · have hsplit := P.eval_eq_leftSplit_mul_rightSplit le_rfl
    have hRK : P.rightSplit K le_rfl = 1 := BidiagProd.rightSplit_self P le_rfl
    rw [hsplit, hRK, Matrix.mul_one, ← P.leftSplitBDRep_eval le_rfl hP]
    exact directDeflate_isExactDeflation (P.leftSplitBDRep_isUnitNormalized K)
      (P.leftSplitBDRep_isNonneg le_rfl hP)
  · rw [P.eval_eq_leftSplit_mul_rightSplit hT_le,
      ← P.leftSplitBDRep_eval hT_le hP, ← P.rightSplitBDRep_eval hT_le hP]
    exact twoFactorDeflate_isExactDeflation (P.leftSplitBDRep_isUnitNormalized T)
      (P.leftSplitBDRep_isNonneg hT_le hP) (P.rightSplitBDRep_isUnitNormalized T hT_le)
      (P.rightSplitBDRep_isNonneg hT_le hP)

/-- **Section 4.3 & Algorithm 3 Overall SVD (`overallSVD`).** Runs `periodicDeflate P` and
assembles the full orthogonal SVD `Matrix.FullSVD (dims 0) (dims K)` via `toFullSVD`. -/
noncomputable def overallSVD {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) :
    Matrix.FullSVD (dims 0) (dims K) :=
  (periodicDeflate P).toFullSVD

/-- **Correctness of Section 4.3 & Algorithm 3 `overallSVD`.** Whenever `P.IsNonneg`,
`overallSVD P` is a valid `Matrix.FullSVD (dims 0) (dims K)` of `P.eval` computing all singular
values identically, revealing positive singular values on `k < P.eval.rank`, and deflating all
zero singular values on `k ≥ P.eval.rank`. -/
theorem overallSVD_isFullSVD {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    (hP : P.IsNonneg) :
    (overallSVD P).IsFullSVD P.eval ∧
      (∀ i : Fin (min (dims 0) (dims K)),
        (overallSVD P).s i = (P.eval.toEuclideanLin).singularValues i) ∧
      (∀ i : Fin (min (dims 0) (dims K)),
        0 < (P.eval.toEuclideanLin).singularValues i ↔ (i : ℕ) < P.eval.rank) ∧
      (∀ k : ℕ, P.eval.rank ≤ k → (P.eval.toEuclideanLin).singularValues k = 0) ∧
      (∀ p : Fin (periodicDeflate P).rBar,
        (P.eval.toEuclideanLin).singularValues p =
          ((periodicDeflate P).coreMatrix.toEuclideanLin).singularValues p) ∧
      (periodicDeflate P).rBar = P.eval.rank := by
  have hex := periodicDeflate_isExactDeflation hP
  rcases hex.toFullSVD_isFullSVD with ⟨hfull, hs_eq, hpos, hzero, hcore⟩
  have hrank : (periodicDeflate P).rBar = P.eval.rank :=
    ((DeflationOutput.isExactDeflation_iff _ _).mp hex).2.2.2.2.2
  exact ⟨hfull, hs_eq, hpos, hzero, hcore, hrank⟩

end PeriodicDeflation

end Papers.arxiv_2510_10502
