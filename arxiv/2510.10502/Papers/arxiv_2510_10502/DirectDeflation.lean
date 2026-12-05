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

public import Papers.arxiv_2510_10502.ZeroScansBD

import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Exact Direct Deflation Algorithm (Section 4.1)

This module formalizes the Section 4.1 exact direct deflation algorithm (`directDeflate`) on
condensed bidiagonal representations `B : BDRep n₀ n_K ℝ` and proves its full correctness
specification (`directDeflate_isExactDeflation`) for Rong Huang and Jungong Xue,
*Exact deflation for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank*
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.directDeflate`: Section 4.1 direct deflation on `BDRep n₀ n_K ℝ`
  (`DeflationOutput n₀ n_K` whose `IsExactDeflation` guarantees orthogonality, positive core
  diagonal, exact block-diagonalization $G^T A V = \mathrm{diag}(\bar{B}, 0)$, and
  $\bar{r} = \mathrm{rank}(A)$).
* `Papers.arxiv_2510_10502.directDeflate_isExactDeflation`: complete correctness theorem for
  `directDeflate`.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.1
  (lines 540–633).

## Formalization Notes

* When column `0` of the trailing active block vanishes (`g_{0, 0} = 0` or `\bar{g}_{0, 1} = 0`)
  or has all zero rows below `0` while terminating with `m' = 0` or `n' = 0`, `chaseZeroCol` must
  be invoked before peeling or terminating whenever `t > 0` and a coupling entry `e_{t-1}` may be
  nonzero (matching the Section 4.2 / Algorithm 2 errata witnessed in `ChaseZeroCol.lean`).
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

section DirectDeflation

mutual
private noncomputable def directDeflateBranch {n₀ n_K : ℕ}
    (t lim n1 m3 : ℕ) (hbound : n1 + m3 ≤ lim) (htn1 : t + n1 ≤ n₀) (htm3 : t + m3 ≤ n_K)
    (B3 : BDRep n1 m3 ℝ) (G2 : Matrix (Fin n₀) (Fin n₀) ℝ) (V3 : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d e : Fin t → ℝ) (ht_chase : t + 1 ≤ n_K) : DeflationOutput n₀ n_K :=
  match n1, m3 with
  | 0, _ =>
    let chase := chaseZeroCol n_K t ht_chase d e
    ⟨t, by omega, by omega, G2, V3 * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  | _ + 1, 0 =>
    let chase := chaseZeroCol n_K t ht_chase d e
    ⟨t, by omega, by omega, G2, V3 * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  | n'' + 1, m'' + 1 =>
    if _h01 : if hm'' : 0 < m'' then B3.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 else False then
      let chase := chaseZeroCol n_K t ht_chase d e
      let V3_del := (V3 * chase.2.2) *
        embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)
      directDeflateLoop t (n'' + 1) m'' htn1 (by omega)
        (deleteColBD (0 : Fin (m'' + 1)) B3) G2 V3_del chase.1 chase.2.1
    else
      let elimR := rightOrthogElimRowAfterSecondBD B3
      let B4' := elimR.1
      let V4 := V3 * embedSubblockOrthog htm3 elimR.2
      let d_new := B4'.g 0 0
      if d_new = 0 then
        let chase := chaseZeroCol n_K t ht_chase d e
        let G5 := G2 * embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ)
        let V5 := (V4 * chase.2.2) * embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)
        directDeflateLoop t n'' m'' (by omega) (by omega) B4'.peelTopLeft G5 V5 chase.1 chase.2.1
      else
        let e_new := if hm : 0 < m'' then d_new * B4'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0
        directDeflateLoop (t + 1) n'' m'' (by omega) (by omega) B4'.peelTopLeft G2 V4
          (Fin.snoc d d_new) (Fin.snoc e (if 0 < m'' then e_new else 0))
termination_by 2 * lim
decreasing_by
  · exact show 2 * ((n'' + 1) + m'') + 1 < 2 * lim by omega
  · exact show 2 * (n'' + m'') + 1 < 2 * lim by omega
  · exact show 2 * (n'' + m'') + 1 < 2 * lim by omega

private noncomputable def directDeflateLoop {n₀ n_K : ℕ} :
    ∀ (t n' m' : ℕ), t + n' ≤ n₀ → t + m' ≤ n_K →
      BDRep n' m' ℝ → Matrix (Fin n₀) (Fin n₀) ℝ → Matrix (Fin n_K) (Fin n_K) ℝ →
      (Fin t → ℝ) → (Fin t → ℝ) → DeflationOutput n₀ n_K
  | t, 0, 0, htn, htm, _, G, V, d, e =>
    ⟨t, by omega, by omega, G, V, d, fun p ↦ e ⟨p, by omega⟩⟩
  | t, 0, _ + 1, _, htm, _, G, V, d, e =>
    let chase := chaseZeroCol n_K t (by omega) d e
    ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
  | t, _ + 1, 0, htn, htm, _, G, V, d, e =>
    ⟨t, by omega, by omega, G, V, d, fun p ↦ e ⟨p, by omega⟩⟩
  | t, n' + 1, m' + 1, htn, htm, B, G, V, d, e =>
    let step1 := deleteZeroRowsFromFirstColBD (n' + 1) (n' + 1) htn le_rfl B G
    let htn1 : t + step1.1 ≤ n₀ := deleteZeroRowsFromFirstColBD_htn htn le_rfl B G
    let hn1_le : step1.1 ≤ n' + 1 :=
      deleteZeroRowsFromFirstColBD_le (n' + 1) (n' + 1) htn le_rfl B G
    let elimL := leftOrthogElimColBD step1.2.1
    let G2 := step1.2.2 * embedSubblockOrthog htn1 elimL.1
    let B2 := elimL.2
    let step3 := deleteZeroColsFromFirstRowBD (m' + 1) (m' + 1) htm le_rfl B2 V
    let htm3 : t + step3.1 ≤ n_K := deleteZeroColsFromFirstRowBD_htm htm le_rfl B2 V
    let hm3_le : step3.1 ≤ m' + 1 :=
      deleteZeroColsFromFirstRowBD_le (m' + 1) (m' + 1) htm le_rfl B2 V
    directDeflateBranch t (n' + 1 + (m' + 1)) step1.1 step3.1 (by omega) htn1 htm3
      step3.2.1 G2 step3.2.2 d e (by omega)
termination_by _ n' m' => 2 * (n' + m') + 1
decreasing_by exact show 2 * (n' + 1 + (m' + 1)) < 2 * (n' + 1 + (m' + 1)) + 1 by omega
end

private lemma elimR_rowCol0_iff {n'' m'' : ℕ}
    (B3 : BDRep (n'' + 1) (m'' + 1) ℝ) :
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
      · have h1 : a = ⟨0, hm3⟩ := Fin.ext ha
        rw [ite_eq_left h1] at h
        rwa [ite_eq_left ha]
      · have h1 : a ≠ ⟨0, hm3⟩ := fun e ↦ ha (congrArg Fin.val e)
        rw [ite_eq_right h1] at h
        rwa [ite_eq_right ha],
     fun b ↦ by
      have h := rightOrthogElimRowAfterSecondBD_snd_firstRowCol B3 ⟨0, hm3⟩ b (Or.inl rfl)
      rw [Matrix.one_apply] at h
      by_cases hb : (b : ℕ) = 0
      · have h1 : (⟨0, hm3⟩ : Fin (m'' + 1)) = b := Fin.ext hb.symm
        rw [ite_eq_left h1] at h
        rwa [ite_eq_left hb]
      · have h1 : (⟨0, hm3⟩ : Fin (m'' + 1)) ≠ b := fun e ↦ hb (congrArg Fin.val e).symm
        rw [ite_eq_right h1] at h
        rwa [ite_eq_right hb]⟩

mutual
private lemma directDeflateBranch_spec {n₀ n_K : ℕ}
    (t lim n1 m3 : ℕ) (hbound : n1 + m3 ≤ lim) (htn1 : t + n1 ≤ n₀) (htm3 : t + m3 ≤ n_K)
    (B3 : BDRep n1 m3 ℝ) (G2 : Matrix (Fin n₀) (Fin n₀) ℝ) (V3 : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d e : Fin t → ℝ) (ht_chase : t + 1 ≤ n_K) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ)
    (hu3 : B3.IsUnitNormalized) (hnn3 : B3.IsNonneg) (hcol0_3 : B3.HasZeroFirstColSubdiag)
    (hbar2_3 : 0 < n1 → B3.HasUnitFirstRowBarFrom 2)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hG2 : G2 ∈ Matrix.orthogonalGroup (Fin n₀) ℝ)
    (hV3 : V3 ∈ Matrix.orthogonalGroup (Fin n_K) ℝ)
    (hmat3 : G2ᵀ * A_init * V3 = deflateStageMatrix n₀ n_K t n1 m3 htn1 htm3 d e B3.eval) :
    (directDeflateBranch t lim n1 m3 hbound htn1 htm3 B3 G2 V3 d e ht_chase).IsExactDeflation
      A_init := by
  cases n1 with
  | zero =>
    rw [directDeflateBranch]
    exact isExactDeflation_chaseDone htn1 htm3 ht_chase hG2 hV3 hd he (Or.inl rfl) hmat3
  | succ n'' =>
    cases m3 with
    | zero =>
      rw [directDeflateBranch]
      exact isExactDeflation_chaseDone htn1 htm3 ht_chase hG2 hV3 hd he (Or.inr rfl) hmat3
    | succ m'' =>
      rw [directDeflateBranch]
      by_cases h01 : if hm'' : 0 < m'' then B3.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 else False
      · rw [dite_eq_left h01]
        have hm'' : 0 < m'' := by by_contra hnot; rw [dite_eq_right hnot] at h01; exact h01
        have hg01 : B3.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 := by rwa [dite_eq_left hm''] at h01
        have hcol0_zero : ∀ r : Fin (n'' + 1), ∀ _ : 0 < m'' + 1, B3.eval r 0 = 0 := fun r _ ↦
          B3.eval_col_eq_zero_of_gBar_firstRow_eq_zero (k := ⟨1, Nat.succ_lt_succ hm''⟩)
            le_rfl (fun _ ↦ hg01) r
        have hchase := chaseZeroCol_spec (n' := n'' + 1) (m' := m'' + 1)
          htn1 htm3 ht_chase d e B3.eval hd he hcol0_zero
        rcases hc_eq : chaseZeroCol n_K t ht_chase d e with ⟨d', e', R_chase⟩
        rw [hc_eq] at hchase
        rcases hchase with ⟨hR_orth, hd', he', he'_last, _, hmul_chase, _⟩
        let B3_del := deleteColBD (0 : Fin (m'' + 1)) B3
        let V3_del := (V3 * R_chase) *
          embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)
        have hV3_del : V3_del ∈ Matrix.orthogonalGroup (Fin n_K) ℝ :=
          Submonoid.mul_mem _ (Submonoid.mul_mem _ hV3 hR_orth)
            (embedSubblockOrthog_mem_orthogonalGroup _ (cycleToEndPerm_mem_orthogonalGroup _ _))
        have hmat_del : G2ᵀ * A_init * V3_del =
            deflateStageMatrix n₀ n_K t (n'' + 1) m'' htn1 (by omega) d' e' B3_del.eval := by
          have hcol0_ev : ∀ r : Fin (n'' + 1), B3.eval r 0 = 0 :=
            fun r ↦ hcol0_zero r (Nat.succ_pos m'')
          calc G2ᵀ * A_init * V3_del
              = ((G2ᵀ * A_init * V3) * R_chase) *
                  embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ) := by
                dsimp [V3_del]; simp only [Matrix.mul_assoc]
            _ = deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d' e' B3.eval *
                  embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ) := by
                rw [hmat3, hmul_chase]
            _ = deflateStageMatrix n₀ n_K t (n'' + 1) ((m'' + 1) - 1) htn1 (by omega) d' e'
                  (deleteCol (0 : Fin (m'' + 1)) B3.eval) :=
                deflateStageMatrix_cycleZeroCol_shrink htn1 htm3 (0 : Fin (m'' + 1)) d' e'
                  B3.eval hcol0_ev (Or.inr he'_last)
            _ = deflateStageMatrix n₀ n_K t (n'' + 1) m'' htn1 (by omega) d' e' B3_del.eval := by
                rw [deleteColBD_eval (0 : Fin (m'' + 1)) hnn3]
                rfl
        dsimp only
        exact directDeflateLoop_spec t (n'' + 1) m'' htn1 (by omega) B3_del G2 V3_del d' e'
          A_init (deleteColBD_isUnitNormalized _ hu3) (deleteColBD_isNonneg _ hnn3)
          hd' he' (fun ht _ ↦ he'_last ht) hG2 hV3_del hmat_del
      · rw [dite_eq_right h01]
        have hbar2_3' := hbar2_3 (Nat.succ_pos n'')
        have hbar1_3 : B3.HasUnitFirstRowBarFrom 1 := by
          rw [BDRep.hasUnitFirstRowBarFrom_def]; intro i j hi hj
          rcases eq_or_lt_of_le hj with h1 | h2
          · have hm'' : 0 < m'' := by have := j.2; omega
            have hne : B3.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ ≠ 0 := fun hz ↦
              h01 (by rw [dite_eq_left hm'']; exact hz)
            rw [show i = 0 from Fin.ext hi,
              show j = ⟨1, Nat.succ_lt_succ hm''⟩ from Fin.ext h1.symm]
            exact (hu3 0 ⟨1, Nat.succ_lt_succ hm''⟩ (by dsimp; omega)).resolve_left hne
          · exact (BDRep.hasUnitFirstRowBarFrom_def 2 B3).mp hbar2_3' i j hi h2
        let elimR := rightOrthogElimRowAfterSecondBD B3
        let B4' := elimR.1
        let V4 := V3 * embedSubblockOrthog htm3 elimR.2
        have hu4' : B4'.IsUnitNormalized := rightOrthogElimRowAfterSecondBD_fst_isUnitNormalized hu3
        have hnn4' : B4'.IsNonneg := rightOrthogElimRowAfterSecondBD_fst_isNonneg hnn3
        have hcol0_4' : B4'.HasZeroFirstColSubdiag :=
          rightOrthogElimRowAfterSecondBD_fst_hasZeroFirstColSubdiag hcol0_3
        have hrow_super := rightOrthogElimRowAfterSecondBD_fst_firstRow_superdiag hbar1_3
        have hrow2_4' : B4'.HasZeroFirstRowSuperdiagFrom 2 := hrow_super.1
        have hbar1_4' : ∀ hm : 0 < m'', B4'.gBar 0 ⟨1, Nat.succ_lt_succ hm⟩ = 1 := fun hm ↦
          (BDRep.hasUnitFirstRowBarFrom_def 1 B4').mp hrow_super.2 0 ⟨1, Nat.succ_lt_succ hm⟩
            rfl le_rfl
        have hV4 : V4 ∈ Matrix.orthogonalGroup (Fin n_K) ℝ :=
          Submonoid.mul_mem _ hV3
            (embedSubblockOrthog_mem_orthogonalGroup htm3
              (rightOrthogElimRowAfterSecondBD_snd_mem_orthogonalGroup B3))
        have hmat4' : G2ᵀ * A_init * V4 =
            deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e B4'.eval := by
          calc G2ᵀ * A_init * V4
              = (G2ᵀ * A_init * V3) * embedSubblockOrthog htm3 elimR.2 := by
                dsimp [V4]; simp only [Matrix.mul_assoc]
            _ = deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e B3.eval *
                  embedSubblockOrthog htm3 elimR.2 := by rw [hmat3]
            _ = deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e
                  (B3.eval * elimR.2) :=
                deflateStageMatrix_mul_embedSubblockOrthog_right htn1 htm3 d e B3.eval _
                  (Or.inl (elimR_rowCol0_iff B3))
            _ = deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e B4'.eval := by
                rw [rightOrthogElimRowAfterSecondBD_fst_eval hnn3 hbar1_3]
        have hpeel := B4'.eval_eq_padOneTopLeft_mul_elemUpp hcol0_4' hrow2_4' hbar1_4'
        let d_new := B4'.g 0 0
        have hpeel_nn := B4'.peelTopLeft_isNonneg hnn4'
        have hpeel_u := B4'.peelTopLeft_isUnitNormalized hu4'
        dsimp only
        by_cases hd0 : d_new = 0
        · rw [ite_eq_left hd0]
          have hchase := chaseZeroCol_spec (n' := n'' + 1) (m' := m'' + 1)
            htn1 htm3 ht_chase d e B4'.eval hd he (fun r hm_pos ↦ by
              have hb_eq : B4'.eval r ⟨0, hm_pos⟩ =
                  (padOneTopLeft B4'.peelTopLeft.eval *
                    elemUpp (m'' + 1) 0 d_new
                      (if hm : 0 < m'' then d_new * B4'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0)) r
                    ⟨0, hm_pos⟩ := by rw [← hpeel]
              rw [hb_eq, hd0]
              simp only [zero_mul, dite_eq_ite, ite_self]
              exact (padOneTopLeft_mul_elemUpp_zero_col0 B4'.peelTopLeft.eval).1 r)
          rcases hc_eq : chaseZeroCol n_K t ht_chase d e with ⟨d', e', R_chase⟩
          rw [hc_eq] at hchase
          rcases hchase with ⟨hR_orth, hd', he', he'_last, _, hmul_chase, _⟩
          have hG5 : G2 * embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ) ∈
              Matrix.orthogonalGroup (Fin n₀) ℝ :=
            Submonoid.mul_mem _ hG2
              (embedSubblockOrthog_mem_orthogonalGroup _ (cycleToEndPerm_mem_orthogonalGroup _ _))
          have hV5 : (V4 * R_chase) * embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ) ∈
              Matrix.orthogonalGroup (Fin n_K) ℝ :=
            Submonoid.mul_mem _ (Submonoid.mul_mem _ hV4 hR_orth)
              (embedSubblockOrthog_mem_orthogonalGroup _ (cycleToEndPerm_mem_orthogonalGroup _ _))
          have hpeel0 : B4'.eval =
              padOneTopLeft B4'.peelTopLeft.eval * elemUpp (m'' + 1) 0 (0 : ℝ) (0 : ℝ) := by
            simpa [d_new, hd0] using hpeel
          have hmat5 :
              (G2 * embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ))ᵀ * A_init *
                  ((V4 * R_chase) * embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)) =
                deflateStageMatrix n₀ n_K t n'' m'' (by omega) (by omega) d' e'
                  B4'.peelTopLeft.eval := by
            calc (G2 * embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ))ᵀ * A_init *
                  ((V4 * R_chase) * embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ))
                = (embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ))ᵀ *
                    ((G2ᵀ * A_init * (V4 * R_chase)) *
                      embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)) := by
                  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
              _ = (embedSubblockOrthog htn1 (cycleToEndPerm (n'' + 1) 0 ℝ))ᵀ *
                    (deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3
                      d' e' B4'.eval *
                      embedSubblockOrthog htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)) := by
                  rw [← Matrix.mul_assoc (G2ᵀ * A_init) V4 R_chase, hmat4', hmul_chase]
              _ = deflateStageMatrix n₀ n_K t n'' m'' (by omega) (by omega) d' e'
                    B4'.peelTopLeft.eval := by
                  rw [hpeel0]
                  exact deflateStageMatrix_peel_zero_diag htn1 htm3 d' e'
                    B4'.peelTopLeft.eval he'_last
          dsimp only
          exact directDeflateLoop_spec t n'' m'' (by omega) (by omega) B4'.peelTopLeft _ _ d' e'
            A_init hpeel_u hpeel_nn hd' he' (fun ht _ ↦ he'_last ht) hG5 hV5 hmat5
        · rw [ite_eq_right hd0]
          have hd_pos : 0 < d_new := lt_of_le_of_ne (hnn4'.2 0 0) (Ne.symm hd0)
          let e_new := if hm : 0 < m'' then d_new * B4'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0
          have he_nn : 0 ≤ if 0 < m'' then e_new else 0 := by
            split_ifs with hm
            · dsimp only [e_new]
              rw [dite_eq_left hm]
              exact mul_nonneg hd_pos.le (hnn4'.2 _ _)
            · exact le_rfl
          have hpeel_blk : B4'.eval =
              blockOneSum B4'.peelTopLeft.eval * elemUpp (m'' + 1) 0 d_new e_new := by
            rw [← padOneTopLeft_eq_blockOneSum]; exact hpeel
          have hmat_next :
              G2ᵀ * A_init * V4 =
                deflateStageMatrix n₀ n_K (t + 1) n'' m'' (by omega) (by omega)
                  (Fin.snoc d d_new) (Fin.snoc e (if 0 < m'' then e_new else 0))
                  B4'.peelTopLeft.eval := by
            rw [hmat4']
            exact deflateStageMatrix_advance htn1 htm3 d e B4'.eval d_new e_new
              B4'.peelTopLeft.eval hpeel_blk
          exact directDeflateLoop_spec (t + 1) n'' m'' (by omega) (by omega) B4'.peelTopLeft
            G2 V4 (Fin.snoc d d_new) (Fin.snoc e (if 0 < m'' then e_new else 0)) A_init
            hpeel_u hpeel_nn
            (fun p ↦ Fin.lastCases (by simpa using hd_pos) (fun q ↦ by simpa using hd q) p)
            (fun p ↦ Fin.lastCases (by simpa using he_nn) (fun q ↦ by simpa using he q) p)
            (fun _ hm0 ↦ by
              have hfin : (⟨(t + 1) - 1, (by omega : (t + 1) - 1 < t + 1)⟩ : Fin (t + 1)) =
                  Fin.last t := Fin.ext (by simp)
              rw [hfin, Fin.snoc_last]
              exact ite_eq_right (by omega))
            hG2 hV4 hmat_next
termination_by 2 * lim
decreasing_by
  · exact show 2 * ((n'' + 1) + m'') + 1 < 2 * lim by omega
  · exact show 2 * (n'' + m'') + 1 < 2 * lim by omega
  · exact show 2 * (n'' + m'') + 1 < 2 * lim by omega

private lemma directDeflateLoop_spec {n₀ n_K : ℕ} :
    ∀ (t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
      (B : BDRep n' m' ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
      (d e : Fin t → ℝ) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ),
      B.IsUnitNormalized → B.IsNonneg →
      (∀ p, 0 < d p) → (∀ p, 0 ≤ e p) →
      (∀ ht : 0 < t, m' = 0 → e ⟨t - 1, by omega⟩ = 0) →
      G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ →
      V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ →
      Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval →
      (directDeflateLoop t n' m' htn htm B G V d e).IsExactDeflation A_init
  | t, 0, 0, htn, htm, B, G, V, d, e, A_init, _, _, hd, he, hterm, hG, hV, hmat => by
    rw [directDeflateLoop]
    exact isExactDeflation_of_done htn htm hG hV hd he (Or.inl rfl) (fun ht ↦ hterm ht rfl) hmat
  | t, 0, m' + 1, htn, htm, B, G, V, d, e, A_init, _, _, hd, he, _, hG, hV, hmat => by
    rw [directDeflateLoop]
    exact isExactDeflation_chaseDone htn htm (by omega) hG hV hd he (Or.inl rfl) hmat
  | t, n' + 1, 0, htn, htm, B, G, V, d, e, A_init, _, _, hd, he, hterm, hG, hV, hmat => by
    rw [directDeflateLoop]
    exact isExactDeflation_of_done htn htm hG hV hd he (Or.inr rfl) (fun ht ↦ hterm ht rfl) hmat
  | t, n' + 1, m' + 1, htn, htm, B, G, V, d, e, A_init, hu, hnn, hd, he, _, hG, hV, hmat => by
    rw [directDeflateLoop]
    have hspec1 := deleteZeroRowsFromFirstColBD_spec (n' + 1) (n' + 1) htn htm le_rfl B G d e
      A_init V hu hnn (fun _ i hi ↦ by exfalso; have := i.2; omega) hG hmat
    rcases hspec1 with ⟨hu1, hnn1, hbar1, hG1, hmat1⟩
    set step1 := deleteZeroRowsFromFirstColBD (n' + 1) (n' + 1) htn le_rfl B G
    set htn1 : t + step1.1 ≤ n₀ := deleteZeroRowsFromFirstColBD_htn htn le_rfl B G
    have hmat1' := hmat1 htn1
    have he2_nn : (leftOrthogElimColBD step1.2.1).2.IsNonneg :=
      leftOrthogElimColBD_snd_isNonneg hnn1
    have hu2 : (leftOrthogElimColBD step1.2.1).2.IsUnitNormalized :=
      leftOrthogElimColBD_snd_isUnitNormalized hu1
    have hbar1_col0 : step1.2.1.HasUnitFirstColBar := hbar1 (Nat.succ_pos m')
    have hcol0_2 : (leftOrthogElimColBD step1.2.1).2.HasZeroFirstColSubdiag :=
      leftOrthogElimColBD_snd_hasZeroFirstColSubdiag hbar1_col0
    have hG2 : step1.2.2 * embedSubblockOrthog htn1 (leftOrthogElimColBD step1.2.1).1 ∈
        Matrix.orthogonalGroup (Fin n₀) ℝ :=
      Submonoid.mul_mem _ hG1
        (embedSubblockOrthog_mem_orthogonalGroup htn1
          (leftOrthogElimColBD_fst_mem_orthogonalGroup step1.2.1))
    have hmat2 :
        (step1.2.2 * embedSubblockOrthog htn1 (leftOrthogElimColBD step1.2.1).1)ᵀ * A_init * V =
          deflateStageMatrix n₀ n_K t step1.1 (m' + 1) htn1 htm d e
            (leftOrthogElimColBD step1.2.1).2.eval := by
      calc (step1.2.2 * embedSubblockOrthog htn1 (leftOrthogElimColBD step1.2.1).1)ᵀ *
              A_init * V
          = (embedSubblockOrthog htn1 (leftOrthogElimColBD step1.2.1).1)ᵀ *
              (step1.2.2ᵀ * A_init * V) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (embedSubblockOrthog htn1 (leftOrthogElimColBD step1.2.1).1)ᵀ *
              deflateStageMatrix n₀ n_K t step1.1 (m' + 1) htn1 htm d e step1.2.1.eval := by
            rw [hmat1']
        _ = deflateStageMatrix n₀ n_K t step1.1 (m' + 1) htn1 htm d e
              ((leftOrthogElimColBD step1.2.1).1ᵀ * step1.2.1.eval) :=
            mul_embedSubblockOrthog_transpose_left htn1 htm d e step1.2.1.eval _
        _ = deflateStageMatrix n₀ n_K t step1.1 (m' + 1) htn1 htm d e
              (leftOrthogElimColBD step1.2.1).2.eval := by
            rw [leftOrthogElimColBD_snd_eval hnn1 hbar1_col0]
    let B2 := (leftOrthogElimColBD step1.2.1).2
    let G2 := step1.2.2 * embedSubblockOrthog htn1 (leftOrthogElimColBD step1.2.1).1
    have hspec3 := deleteZeroColsFromFirstRowBD_spec (m' + 1) (m' + 1) htn1 htm le_rfl B2 V d e
      A_init G2 hu2 he2_nn hcol0_2 (fun _ j hj ↦ by exfalso; have := j.2; omega) hV hmat2
    rcases hspec3 with ⟨hu3, hnn3, hcol0_3, hbar2_row0, hV3, hmat3⟩
    set step3 := deleteZeroColsFromFirstRowBD (m' + 1) (m' + 1) htm le_rfl B2 V
    set htm3 : t + step3.1 ≤ n_K := deleteZeroColsFromFirstRowBD_htm htm le_rfl B2 V
    have hmat3' := hmat3 htm3
    have hn1_le : step1.1 ≤ n' + 1 :=
      deleteZeroRowsFromFirstColBD_le (n' + 1) (n' + 1) htn le_rfl B G
    have hm3_le : step3.1 ≤ m' + 1 :=
      deleteZeroColsFromFirstRowBD_le (m' + 1) (m' + 1) htm le_rfl B2 V
    exact directDeflateBranch_spec t (n' + 1 + (m' + 1)) step1.1 step3.1 (by omega) htn1 htm3
      step3.2.1 G2 step3.2.2 d e (by omega) A_init hu3 hnn3 hcol0_3 hbar2_row0 hd he hG2 hV3
      hmat3'
termination_by _ n' m' => 2 * (n' + m') + 1
decreasing_by exact show 2 * (n' + 1 + (m' + 1)) < 2 * (n' + 1 + (m' + 1)) + 1 by omega
end

/-- **Section 4.1 Direct Deflation (`directDeflate`).** Given a unit-normalized nonnegative
condensed representation `B : BDRep n₀ n_K ℝ`, outputs orthogonal `G`, `V` and full-rank
upper bidiagonal core `barB = Matrix.upperBidiag d e` with zero singular values deflated. -/
noncomputable def directDeflate {n₀ n_K : ℕ} (B : BDRep n₀ n_K ℝ) : DeflationOutput n₀ n_K :=
  directDeflateLoop 0 n₀ n_K (by omega) (by omega) B 1 1 Fin.elim0 Fin.elim0

/-- **Correctness of Section 4.1 `directDeflate`.** Whenever `B.IsUnitNormalized` and
`B.IsNonneg`, `directDeflate B` satisfies `IsExactDeflation B.eval`. -/
theorem directDeflate_isExactDeflation {n₀ n_K : ℕ} {B : BDRep n₀ n_K ℝ}
    (hu : B.IsUnitNormalized) (hnn : B.IsNonneg) :
    (directDeflate B).IsExactDeflation B.eval :=
  directDeflateLoop_spec 0 n₀ n_K (by omega) (by omega) B 1 1 Fin.elim0 Fin.elim0 B.eval hu hnn
    (fun p ↦ Fin.elim0 p) (fun p ↦ Fin.elim0 p) (fun ht _ ↦ False.elim (Nat.not_lt_zero 0 ht))
    (OneMemClass.one_mem _) (OneMemClass.one_mem _)
    (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, deflateStageMatrix_zero])

end DirectDeflation

end Papers.arxiv_2510_10502
