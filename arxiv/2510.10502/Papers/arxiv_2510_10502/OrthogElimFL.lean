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

public import Papers.arxiv_2510_10502.FactorCondenseFL

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Absorption, Left Orthogonal Column Elimination, and Peeling Helpers

This module formalizes floating-point inverse-factor absorption (`absorbColElimRightBDFL`,
`absorbRowElimLeftBDFL`), backward-stable floating-point orthogonal first-column elimination
(`leftOrthogElimColBDFL`), symmetry of `SVRelApprox`, `PosScaled` propagation across
`zeroFirstCol`/`zeroFirstRowFrom`/`peelTopLeft`, and constant-step `deflateStageMatrix` peeling and
orthogonal singular-value lifting helpers for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.SVRelApprox.symm`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_peel_advance_rel`,
  `Papers.arxiv_2510_10502.sv_rank_of_minor_pert`: symmetry of `SVRelApprox`, constant-step
  stage peeling perturbation, and rank/`SVRelApprox` stage lifting.
* `Papers.arxiv_2510_10502.absorbColElimRightBDFL`,
  `Papers.arxiv_2510_10502.absorbRowElimLeftBDFL`: floating-point two-factor elimination
  absorption with `O(r * dim * μ)` minor bounds.
* `Papers.arxiv_2510_10502.leftOrthogElimColBDFL`,
  `Papers.arxiv_2510_10502.leftOrthogElimColBDFL_spec`,
  `Papers.arxiv_2510_10502.leftOrthogElimColBDFL_twoFactor_stage_sv`: backward-stable
  floating-point left column orthogonal elimination with `SVRelApprox` stage bounds.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Sections 4.1–4.3
  (lines 540–908).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

noncomputable section

/-! ### 1. `SVRelApprox.symm`, `PosScaled` Propagation, and Stage Lifting Helpers -/

section StageAndPosScaleHelpers

/-- Symmetry of `SVRelApprox N μ` whenever `0 ≤ μ` and `2 * N * μ < 1`. -/
theorem SVRelApprox.symm {N : ℕ} {μ σ σHat : ℝ} (h2Nμ : 2 * (N : ℝ) * μ < 1)
    (h : SVRelApprox N μ σ σHat) : SVRelApprox N μ σHat σ := by
  obtain ⟨α, hlo, hhi, hσ⟩ := (svRelApprox_iff N μ σ σHat).mp h
  set E : ℝ := 2 * (N : ℝ) * μ
  have h1E : 0 < 1 - E := by linarith
  have hα_pos : 0 < α := h1E.trans_le hlo
  refine (svRelApprox_iff N μ σHat σ).mpr ⟨α⁻¹, ?_, inv_anti₀ h1E hlo,
    by rw [hσ, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]⟩
  simpa using inv_anti₀ hα_pos hhi

lemma BDRep.PosScaled.gBar_eq {n m : ℕ} {B₀ B : BDRep n m ℝ} (h : BDRep.PosScaled B₀ B)
    (i : Fin n) (j : Fin m) : B.gBar i j = B₀.gBar i j :=
  ((BDRep.posScaled_def B₀ B).mp h).1 i j

lemma BDRep.PosScaled.g_posScale {n m : ℕ} {B₀ B : BDRep n m ℝ} (h : BDRep.PosScaled B₀ B)
    (i : Fin n) (j : Fin m) : PosScale (B₀.g i j) (B.g i j) :=
  ((BDRep.posScaled_def B₀ B).mp h).2 i j

lemma BDRep.PosScaled.zeroFirstCol {n m : ℕ} {B₀ B : BDRep n m ℝ} (h : BDRep.PosScaled B₀ B) :
    BDRep.PosScaled B₀.zeroFirstCol B.zeroFirstCol :=
  (BDRep.posScaled_def _ _).mpr
    ⟨fun i j ↦ by rw [BDRep.zeroFirstCol_gBar, BDRep.zeroFirstCol_gBar]; exact h.gBar_eq i j,
     fun i j ↦ by
       rw [BDRep.zeroFirstCol_g, BDRep.zeroFirstCol_g]
       exact PosScale.ite Iff.rfl (.refl 0) (h.g_posScale i j)⟩

lemma BDRep.PosScaled.zeroFirstRowFrom {n m : ℕ} (a : ℕ) {B₀ B : BDRep n m ℝ}
    (h : BDRep.PosScaled B₀ B) :
    BDRep.PosScaled (B₀.zeroFirstRowFrom a) (B.zeroFirstRowFrom a) :=
  (BDRep.posScaled_def _ _).mpr
    ⟨fun i j ↦ by
       rw [BDRep.zeroFirstRowFrom_gBar, BDRep.zeroFirstRowFrom_gBar]; exact h.gBar_eq i j,
     fun i j ↦ by
       rw [BDRep.zeroFirstRowFrom_g, BDRep.zeroFirstRowFrom_g]
       exact PosScale.ite Iff.rfl (.refl 0) (h.g_posScale i j)⟩

lemma BDRep.PosScaled.peelTopLeft {n m : ℕ} {B₀ B : BDRep (n + 1) (m + 1) ℝ}
    (h : BDRep.PosScaled B₀ B) : BDRep.PosScaled B₀.peelTopLeft B.peelTopLeft :=
  (BDRep.posScaled_def _ _).mpr
    ⟨fun i j ↦ by rw [BDRep.peelTopLeft_gBar, BDRep.peelTopLeft_gBar]; exact h.gBar_eq _ _,
     fun i j ↦ by rw [BDRep.peelTopLeft_g, BDRep.peelTopLeft_g]; exact h.g_posScale _ _⟩

lemma BDRep.PosScaled.hasUnitFirstColBar_iff {n m : ℕ} {B₀ B : BDRep n m ℝ}
    (h : BDRep.PosScaled B₀ B) : B.HasUnitFirstColBar ↔ B₀.HasUnitFirstColBar := by
  rw [BDRep.hasUnitFirstColBar_def, BDRep.hasUnitFirstColBar_def]
  simp only [h.gBar_eq]

lemma BDRep.PosScaled.hasUnitFirstRowBarFrom_iff {n m : ℕ} (a : ℕ) {B₀ B : BDRep n m ℝ}
    (h : BDRep.PosScaled B₀ B) :
    B.HasUnitFirstRowBarFrom a ↔ B₀.HasUnitFirstRowBarFrom a := by
  rw [BDRep.hasUnitFirstRowBarFrom_def, BDRep.hasUnitFirstRowBarFrom_def]
  simp only [h.gBar_eq]

lemma deflateStageMatrix_orthog_left_sv_rank {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (d e : Fin t → ℝ)
    (A : Matrix (Fin n') (Fin m') ℝ) {Q : Matrix (Fin n') (Fin n') ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n') ℝ) :
    (deflateStageMatrix n₀ n_K t n' m' htn htm d e (Qᵀ * A)).rank =
      (deflateStageMatrix n₀ n_K t n' m' htn htm d e A).rank ∧
      ((deflateStageMatrix n₀ n_K t n' m' htn htm d e (Qᵀ * A)).toEuclideanLin).singularValues =
        ((deflateStageMatrix n₀ n_K t n' m' htn htm d e A).toEuclideanLin).singularValues := by
  rw [← mul_embedSubblockOrthog_transpose_left htn htm d e A Q]
  have hE : embedSubblockOrthog (R := ℝ) htn Q ∈ Matrix.orthogonalGroup (Fin n₀) ℝ :=
    embedSubblockOrthog_mem_orthogonalGroup htn hQ
  have hEt : (embedSubblockOrthog (R := ℝ) htn Q)ᵀ ∈ Matrix.orthogonalGroup (Fin n₀) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n₀) ℝ).mp hE
  have hunit : IsUnit (embedSubblockOrthog (R := ℝ) htn Q)ᵀ.det := by
    have hmul : (embedSubblockOrthog (R := ℝ) htn Q)ᵀ * embedSubblockOrthog (R := ℝ) htn Q = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n₀) ℝ).mp hE
    exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  exact ⟨Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunit,
    singularValues_orthogonal_mul_eq hEt _⟩

lemma deflateStageMatrix_orthog_right_sv_rank {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (d e : Fin t → ℝ)
    (A : Matrix (Fin n') (Fin m') ℝ) {Q : Matrix (Fin m') (Fin m') ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m') ℝ)
    (hQ0 : ∀ hm' : 0 < m',
      (∀ a : Fin m', Q a ⟨0, hm'⟩ = if (a : ℕ) = 0 then 1 else 0) ∧
      (∀ b : Fin m', Q ⟨0, hm'⟩ b = if (b : ℕ) = 0 then 1 else 0)) :
    (deflateStageMatrix n₀ n_K t n' m' htn htm d e (A * Q)).rank =
      (deflateStageMatrix n₀ n_K t n' m' htn htm d e A).rank ∧
      ((deflateStageMatrix n₀ n_K t n' m' htn htm d e (A * Q)).toEuclideanLin).singularValues =
        ((deflateStageMatrix n₀ n_K t n' m' htn htm d e A).toEuclideanLin).singularValues := by
  rw [← deflateStageMatrix_mul_embedSubblockOrthog_right htn htm d e A Q (Or.inl hQ0)]
  have hE : embedSubblockOrthog (R := ℝ) htm Q ∈ Matrix.orthogonalGroup (Fin n_K) ℝ :=
    embedSubblockOrthog_mem_orthogonalGroup htm hQ
  have hunit : IsUnit (embedSubblockOrthog (R := ℝ) htm Q).det := by
    have hmul : embedSubblockOrthog (R := ℝ) htm Q * (embedSubblockOrthog (R := ℝ) htm Q)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n_K) ℝ).mp hE
    exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  exact ⟨Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunit,
    singularValues_mul_orthogonal_eq _ hE⟩

/-- Stage-level singular-value and rank perturbation bridge for `deflateStageMatrix` induced by
a trailing-block minor perturbation. -/
theorem sv_rank_of_minor_pert {n₀ n_K t n' m' N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (h2Nμ : 2 * (N : ℝ) * μ < 1) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    {A A' : Matrix (Fin n') (Fin m') ℝ} (hA : A.IsTotallyNonnegRect)
    (hp : HasRelMinorPerturb (stepRelBound N μ) A A') :
    let M := deflateStageMatrix n₀ n_K t n' m' htn htm d e A
    let M' := deflateStageMatrix n₀ n_K t n' m' htn htm d e A'
    M'.rank = M.rank ∧ ∀ i : Fin (min n₀ n_K),
      SVRelApprox N μ ((M.toEuclideanLin).singularValues i)
        ((M'.toEuclideanLin).singularValues i) := by
  have hm := hasRelMinorPerturb_deflateStageMatrix hμ0 hμ1 htn htm hd he hA
    (fun p ↦ relApprox_refl μ (d p)) (fun p ↦ relApprox_refl μ (e p)) hp
  rw [Nat.zero_mul, Nat.add_zero] at hm
  exact SVRelApprox.of_minorPerturb hμ0 h2Nμ
    (deflateStageMatrix_isTotallyNonnegRect htn htm hd he hA) hm

/-- Constant-step (`t`-independent) minor perturbation across a peeling advance step. -/
theorem deflateStageMatrix_peel_advance_rel {n₀ n_K t n'' m'' k_de : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (htn : t + (n'' + 1) ≤ n₀) (htm : t + (m'' + 1) ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    {A_trail : Matrix (Fin (n'' + 1)) (Fin (m'' + 1)) ℝ}
    {A_next : Matrix (Fin n'') (Fin m'') ℝ} (hA_cn : A_next.IsTotallyNonnegRect)
    (d_ex e_ex d_hat e_hat : ℝ) (hd_ex : 0 ≤ d_ex) (he_ex : 0 ≤ e_ex)
    (hA : A_trail = blockOneSum A_next * elemUpp (m'' + 1) 0 d_ex e_ex)
    (hd_rel : RelApprox k_de μ d_ex d_hat)
    (he_rel : RelApprox k_de μ (if 0 < m'' then e_ex else 0) (if 0 < m'' then e_hat else 0)) :
    HasRelMinorPerturb (stepRelBound k_de μ)
      (deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn htm d e A_trail)
      (deflateStageMatrix n₀ n_K (t + 1) n'' m'' (by omega) (by omega)
        (Fin.snoc d d_hat) (Fin.snoc e (if 0 < m'' then e_hat else 0)) A_next) := by
  rw [deflateStageMatrix_advance htn htm d e A_trail d_ex e_ex A_next hA,
    deflateStageMatrix_eq_stageTrailFactor_mul_biupp,
    deflateStageMatrix_eq_stageTrailFactor_mul_biupp]
  let d1' : Fin (t + 1) → ℝ := Fin.snoc d d_ex
  let e1' : Fin (t + 1) → ℝ := Fin.snoc e (if 0 < m'' then e_ex else 0)
  let d2' : Fin (t + 1) → ℝ := Fin.snoc d d_hat
  let e2' : Fin (t + 1) → ℝ := Fin.snoc e (if 0 < m'' then e_hat else 0)
  let d1 : ℕ → ℝ := fun p ↦ if hp : p < t + 1 then d1' ⟨p, hp⟩ else 1
  let e1 : ℕ → ℝ := fun p ↦ if hp : p < t + 1 then e1' ⟨p, hp⟩ else 0
  let d2 : ℕ → ℝ := fun p ↦ if hp : p < t + 1 then d2' ⟨p, hp⟩ else 1
  let e2 : ℕ → ℝ := fun p ↦ if hp : p < t + 1 then e2' ⟨p, hp⟩ else 0
  rw [← biupp_mul_biupp n_K (Nat.zero_le t) (Nat.le_succ t),
    ← biupp_mul_biupp n_K (Nat.zero_le t) (Nat.le_succ t)]
  have hpre_eq : biupp n_K 0 t d2 e2 = biupp n_K 0 t d1 e1 := by
    refine biupp_congr_active (fun p _ ↦ ?_) (fun p _ ↦ ?_) <;>
    · split_ifs with hpt
      · have hp1 : p < t + 1 := by omega
        have hcast : (⟨p, hp1⟩ : Fin (t + 1)) = Fin.castSucc ⟨p, hpt.2⟩ := Fin.ext rfl
        simp only [d1, d2, e1, e2, d1', d2', e1', e2', dite_eq_left hp1, hcast, Fin.snoc_castSucc]
      · rfl
  rw [hpre_eq]
  have hsuf1 : biupp n_K t (t + 1) d1 e1 = elemUpp n_K t d_ex (if 0 < m'' then e_ex else 0) := by
    rw [biupp_eq_rangeProdDesc, rangeProdDesc_succ_left (lt_add_one t),
      rangeProdDesc_of_le le_rfl, Matrix.one_mul]
    have hlast : (⟨t, lt_add_one t⟩ : Fin (t + 1)) = Fin.last t := Fin.ext rfl
    simp [d1, e1, d1', e1', hlast, Fin.snoc_last]
  have hsuf2 : biupp n_K t (t + 1) d2 e2 = elemUpp n_K t d_hat (if 0 < m'' then e_hat else 0) := by
    rw [biupp_eq_rangeProdDesc, rangeProdDesc_succ_left (lt_add_one t),
      rangeProdDesc_of_le le_rfl, Matrix.one_mul]
    have hlast : (⟨t, lt_add_one t⟩ : Fin (t + 1)) = Fin.last t := Fin.ext rfl
    simp [d2, e2, d2', e2', hlast, Fin.snoc_last]
  rw [hsuf1, hsuf2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hst_cn :
      (stageTrailFactor n₀ n_K (t + 1) n'' m'' (by omega) (by omega) A_next).IsTotallyNonnegRect :=
    stageTrailFactor_isTotallyNonnegRect (by omega) (by omega) hA_cn
  have hcn_u : (elemUpp n_K t d_ex (if 0 < m'' then e_ex else 0)).IsTotallyNonnegRect :=
    isTotallyNonnegRect_elemUpp n_K t hd_ex (by split_ifs; exacts [he_ex, le_rfl])
  have hcn_pre : (biupp n_K 0 t d1 e1).IsTotallyNonnegRect :=
    isTotallyNonnegRect_biupp n_K 0 t
      (fun p _ hp ↦ by
        have hp1 : p < t + 1 := by omega
        have hcast : (⟨p, hp1⟩ : Fin (t + 1)) = Fin.castSucc ⟨p, hp⟩ := Fin.ext rfl
        simp only [d1, d1', dite_eq_left hp1, hcast, Fin.snoc_castSucc]; exact hd _)
      (fun p _ hp ↦ by
        have hp1 : p < t + 1 := by omega
        have hcast : (⟨p, hp1⟩ : Fin (t + 1)) = Fin.castSucc ⟨p, hp⟩ := Fin.ext rfl
        simp only [e1, e1', dite_eq_left hp1, hcast, Fin.snoc_castSucc]; exact he _)
  have hstep1 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hst_cn hcn_u
    (refl_step μ _) (hasRelMinorPerturb_elemUpp_rel n_K t hμ0 hμ1 hd_rel he_rel)
  rw [Nat.zero_add] at hstep1
  have hstep2 := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hst_cn.mul hcn_u) hcn_pre
    hstep1 (refl_step μ _)
  rwa [Nat.add_zero] at hstep2

end StageAndPosScaleHelpers

/-! ### 2. Floating-Point Inverse-Factor Absorption (`absorbColElimRightBDFL`,
`absorbRowElimLeftBDFL`) -/

section AbsorptionFL

private def foldRightElemLowDescFL {n m : ℕ} (v : ℕ → ℝ) :
    ℕ → BDRep n m ℝ → RoundEnv → BDRep n m ℝ
  | 0, B, _ => B
  | d + 1, B, ρ =>
    foldRightElemLowDescFL v d (rightMulElemLowBDFL d 1 (v d) B (ρ.sub 0)) (ρ.sub 1)

private theorem foldRightElemLowDescFL_unit {n m : ℕ} (v : ℕ → ℝ) :
    ∀ d {B : BDRep n m ℝ} (ρ : RoundEnv), B.IsUnitNormalized →
      (foldRightElemLowDescFL v d B ρ).IsUnitNormalized
  | 0, _, _, hB => hB
  | d + 1, _, ρ, hB =>
    foldRightElemLowDescFL_unit v d (ρ.sub 1)
      (rightMulElemLowBDFL_isUnitNormalized d 1 (v d) hB (ρ.sub 0))

private theorem foldRightElemLowDescFL_spec {n m : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {v₀ v : ℕ → ℝ} :
    ∀ (d : ℕ) (ρ : RoundEnv) {B₀ B : BDRep n m ℝ}, ρ.BoundedBy μ →
      (∀ p < d, 0 ≤ v₀ p ∧ PosScale (v₀ p) (v p)) →
      B₀.IsNonneg → B₀.IsUnitNormalized → B₀.PosScaled B →
      let res₀ := foldRightElemLowDescFL v₀ d B₀ RoundEnv.zero
      let res := foldRightElemLowDescFL v d B ρ
      res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
        res₀.eval = B₀.eval * rangeProdDesc 0 d (fun p ↦ elemLow m p 1 (v₀ p)) ∧
        res₀.PosScaled res ∧ res.IsNonneg ∧ res.IsUnitNormalized ∧
        HasRelMinorPerturb (stepRelBound (d * (60 * (n + 1))) μ)
          (B.eval * rangeProdDesc 0 d (fun p ↦ elemLow m p 1 (v p))) res.eval
  | 0, _, _, _, _, _, hB₀, hB₀_u, hpsB => by
    refine ⟨hB₀, hB₀_u, by simp [foldRightElemLowDescFL], hpsB, hpsB.isNonneg hB₀,
      hpsB.sameSign.isUnitNormalized hB₀_u, ?_⟩
    rw [foldRightElemLowDescFL, rangeProdDesc_of_le le_rfl, Matrix.mul_one, Nat.zero_mul]
    exact refl_step μ _
  | d + 1, ρ, B₀, B, hρ, hv, hB₀, hB₀_u, hpsB => by
    obtain ⟨hv_nn, hv_ps⟩ := hv d (Nat.lt_succ_self d)
    obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, hm_pert⟩ := rightMulElemLowBDFL_spec d hμ0 hμ1
      (hρ.sub 0) zero_le_one hv_nn hB₀ hB₀_u (.refl 1) hv_ps hpsB
    obtain ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, hr_nn, hr_u, hr_pert⟩ :=
      foldRightElemLowDescFL_spec hμ0 hμ1 d (ρ.sub 1) (hρ.sub 1)
        (fun p hp ↦ hv p (Nat.lt_succ_of_lt hp)) hm0_nn hm0_u hm_ps
    dsimp only [foldRightElemLowDescFL]; rw [RoundEnv.sub_zero, RoundEnv.sub_zero]
    refine ⟨hr0_nn, hr0_u, ?_, hr_ps, hr_nn, hr_u, ?_⟩
    · rw [hr0_ev, hm0_ev, rangeProdDesc_succ_right (Nat.zero_le d), Matrix.mul_assoc]
    · have hrp_cn : (rangeProdDesc 0 d (fun p ↦ elemLow m p 1 (v p))).IsTotallyNonnegRect :=
        isTotallyNonnegRect_rangeProdDesc fun p _ hp ↦ isTotallyNonnegRect_elemLow m p zero_le_one
          ((hv p (Nat.lt_succ_of_lt hp)).2.nonneg (hv p (Nat.lt_succ_of_lt hp)).1)
      have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
        ((B.isTotallyNonnegRect (hpsB.isNonneg hB₀)).mul
          (isTotallyNonnegRect_elemLow m d zero_le_one (hv_ps.nonneg hv_nn)))
        hrp_cn hm_pert (refl_step μ _)
      rw [Nat.add_zero, Matrix.mul_assoc B.eval,
        ← rangeProdDesc_succ_right (f := fun p ↦ elemLow m p 1 (v p)) (Nat.zero_le d)] at hmul
      have hcomp := hmul.trans_stepRelBound hμ0 hμ1 hr_pert
      exact hcomp.mono (stepRelBound_mono_left (le_of_eq (by ring)) hμ0 hμ1)

/-- Floating-point subtraction-free right-absorption of `elimFirstColInvFactor B₁` into `B₂`. -/
def absorbColElimRightBDFL {n₀ r m : ℕ} (B₂ : BDRep n₀ r ℝ) (B₁ : BDRep r m ℝ) (ρ : RoundEnv) :
    BDRep n₀ r ℝ :=
  if hm : 0 < m then
    foldRightElemLowDescFL (fun p ↦ if hp : p + 1 < r then B₁.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0)
      (r - 1) B₂ ρ
  else B₂

theorem absorbColElimRightBDFL_isUnitNormalized {n₀ r m : ℕ} {B₂ : BDRep n₀ r ℝ}
    (hB₂ : B₂.IsUnitNormalized) (B₁ : BDRep r m ℝ) (ρ : RoundEnv) :
    (absorbColElimRightBDFL B₂ B₁ ρ).IsUnitNormalized := by
  dsimp [absorbColElimRightBDFL]; split_ifs
  exacts [foldRightElemLowDescFL_unit _ (r - 1) ρ hB₂, hB₂]

/-- Full floating-point specification of `absorbColElimRightBDFL`. -/
theorem absorbColElimRightBDFL_spec {n₀ r m : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {B₂₀ B₂ : BDRep n₀ r ℝ} (hB₂₀ : B₂₀.IsNonneg) (hB₂₀_u : B₂₀.IsUnitNormalized)
    (hps₂ : B₂₀.PosScaled B₂) {B₁₀ B₁ : BDRep r m ℝ} (hB₁₀ : B₁₀.IsNonneg)
    (hps₁ : B₁₀.PosScaled B₁) (hbar : B₁.HasUnitFirstColBar) :
    let res₀ := absorbColElimRightBDFL B₂₀ B₁₀ RoundEnv.zero
    let res := absorbColElimRightBDFL B₂ B₁ ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = (absorbColElimRightBD B₂₀ B₁₀).eval ∧
      res₀.PosScaled res ∧ res.IsNonneg ∧ res.IsUnitNormalized ∧
      HasRelMinorPerturb (stepRelBound ((r - 1) * (60 * (n₀ + 1))) μ)
        (B₂.eval * B₁.eval) (res.eval * B₁.zeroFirstCol.eval) := by
  dsimp only [absorbColElimRightBDFL]; split_ifs with hm
  · have hv : ∀ p < r - 1,
        0 ≤ (if hp : p + 1 < r then B₁₀.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0) ∧
          PosScale (if hp : p + 1 < r then B₁₀.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0)
            (if hp : p + 1 < r then B₁.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0) := fun p _ ↦ by
      split_ifs with hp; exacts [⟨hB₁₀.2 _ _, hps₁.g_posScale _ _⟩, ⟨le_rfl, .refl 0⟩]
    obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_u, h_pert⟩ :=
      foldRightElemLowDescFL_spec hμ0 hμ1 (r - 1) ρ hρ hv hB₂₀ hB₂₀_u hps₂
    refine ⟨h0_nn, h0_u, ?_, h_ps, h_nn, h_u, ?_⟩
    · rw [absorbColElimRightBD_eval hB₂₀ hB₁₀, h0_ev, elimFirstColInvFactor_def, dite_eq_left hm]
    · have hB₁_nn : B₁.IsNonneg := hps₁.isNonneg hB₁₀
      have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
        ((B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)).mul
          (isTotallyNonnegRect_rangeProdDesc fun p _ _ ↦
            isTotallyNonnegRect_elemLow r p zero_le_one
              (by split_ifs; exacts [hB₁_nn.2 _ _, le_rfl])))
        (B₁.zeroFirstCol.isTotallyNonnegRect (B₁.zeroFirstCol_isNonneg hB₁_nn))
        h_pert (refl_step μ B₁.zeroFirstCol.eval)
      rw [Nat.add_zero] at hmul
      have hlhs :
          (B₂.eval * rangeProdDesc 0 (r - 1)
            (fun p ↦ elemLow r p 1 (if hp : p + 1 < r then B₁.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0))) *
            B₁.zeroFirstCol.eval = B₂.eval * B₁.eval := by
        have hinv2 : rangeProdDesc 0 (r - 1)
              (fun p ↦ elemLow r p 1 (if hp : p + 1 < r then B₁.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0)) =
            elimFirstColInvFactor B₁ := by rw [elimFirstColInvFactor_def, dite_eq_left hm]
        rw [hinv2, B₁.zeroFirstCol_eval hbar, Matrix.mul_assoc B₂.eval,
          ← Matrix.mul_assoc (elimFirstColInvFactor B₁), elimFirstColInvFactor_mul_self,
          Matrix.one_mul]
      rwa [hlhs] at hmul
  · have hm0 : m = 0 := by omega
    subst hm0
    have heq0 : (absorbColElimRightBD B₂₀ B₁₀).eval = B₂₀.eval := by
      rw [absorbColElimRightBD_eval hB₂₀ hB₁₀, elimFirstColInvFactor_def,
        dite_eq_right (Nat.not_lt_zero 0), Matrix.mul_one]
    have hz1 : B₁.zeroFirstCol.eval = B₁.eval := by ext i j; exact Fin.elim0 j
    rw [heq0, hz1]
    exact ⟨hB₂₀, hB₂₀_u, rfl, hps₂, hps₂.isNonneg hB₂₀, hps₂.sameSign.isUnitNormalized hB₂₀_u,
      hasRelMinorPerturb_of_eq hμ0 hμ1 rfl⟩

private def foldLeftElemUppAscFL {n m : ℕ} (v : ℕ → ℝ) :
    ℕ → BDRep n m ℝ → RoundEnv → BDRep n m ℝ
  | 0, B, _ => B
  | d + 1, B, ρ => foldLeftElemUppAscFL v d (leftMulElemUppBDFL d 1 (v d) B (ρ.sub 0)) (ρ.sub 1)

private theorem foldLeftElemUppAscFL_unit {n m : ℕ} (v : ℕ → ℝ) :
    ∀ d {B : BDRep n m ℝ} (ρ : RoundEnv), B.IsUnitNormalized →
      (foldLeftElemUppAscFL v d B ρ).IsUnitNormalized
  | 0, _, _, hB => hB
  | d + 1, _, ρ, hB =>
    foldLeftElemUppAscFL_unit v d (ρ.sub 1)
      (leftMulElemUppBDFL_isUnitNormalized d 1 (v d) hB (ρ.sub 0))

private theorem foldLeftElemUppAscFL_firstCol {n m : ℕ} (v : ℕ → ℝ) :
    ∀ d {B : BDRep n m ℝ} (ρ : RoundEnv), B.HasZeroFirstColSubdiag →
      (foldLeftElemUppAscFL v d B ρ).HasZeroFirstColSubdiag
  | 0, _, _, hcol => hcol
  | d + 1, _, ρ, hcol =>
    foldLeftElemUppAscFL_firstCol v d (ρ.sub 1)
      ((BDRep.hasZeroFirstColSubdiag_def _).mpr fun i j hj hi ↦
        leftMulElemUppBDFL_firstCol_subdiag d 1 (v d) (ρ.sub 0)
          ((BDRep.hasZeroFirstColSubdiag_def _).mp hcol) i j hj hi)

private theorem foldLeftElemUppAscFL_spec {n m : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {v₀ v : ℕ → ℝ} :
    ∀ (d : ℕ) (ρ : RoundEnv) {B₀ B : BDRep n m ℝ}, ρ.BoundedBy μ →
      (∀ p < d, 0 ≤ v₀ p ∧ PosScale (v₀ p) (v p)) →
      B₀.IsNonneg → B₀.IsUnitNormalized → B₀.PosScaled B →
      let res₀ := foldLeftElemUppAscFL v₀ d B₀ RoundEnv.zero
      let res := foldLeftElemUppAscFL v d B ρ
      res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
        res₀.eval = rangeProdAsc 0 d (fun p ↦ elemUpp n p 1 (v₀ p)) * B₀.eval ∧
        res₀.PosScaled res ∧ res.IsNonneg ∧ res.IsUnitNormalized ∧
        HasRelMinorPerturb (stepRelBound (d * (60 * (m + 1))) μ)
          (rangeProdAsc 0 d (fun p ↦ elemUpp n p 1 (v p)) * B.eval) res.eval
  | 0, _, _, _, _, _, hB₀, hB₀_u, hpsB => by
    refine ⟨hB₀, hB₀_u, by simp [foldLeftElemUppAscFL], hpsB, hpsB.isNonneg hB₀,
      hpsB.sameSign.isUnitNormalized hB₀_u, ?_⟩
    rw [foldLeftElemUppAscFL, rangeProdAsc_of_le le_rfl, Matrix.one_mul, Nat.zero_mul]
    exact refl_step μ _
  | d + 1, ρ, B₀, B, hρ, hv, hB₀, hB₀_u, hpsB => by
    obtain ⟨hv_nn, hv_ps⟩ := hv d (Nat.lt_succ_self d)
    obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, hm_pert⟩ := leftMulElemUppBDFL_spec d hμ0 hμ1
      (hρ.sub 0) zero_le_one hv_nn hB₀ hB₀_u (.refl 1) hv_ps hpsB
    obtain ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, hr_nn, hr_u, hr_pert⟩ :=
      foldLeftElemUppAscFL_spec hμ0 hμ1 d (ρ.sub 1) (hρ.sub 1)
        (fun p hp ↦ hv p (Nat.lt_succ_of_lt hp)) hm0_nn hm0_u hm_ps
    dsimp only [foldLeftElemUppAscFL]; rw [RoundEnv.sub_zero, RoundEnv.sub_zero]
    refine ⟨hr0_nn, hr0_u, ?_, hr_ps, hr_nn, hr_u, ?_⟩
    · rw [hr0_ev, hm0_ev, ← Matrix.mul_assoc, ← rangeProdAsc_succ_right (Nat.zero_le d)]
    · have hrp_cn : (rangeProdAsc 0 d (fun p ↦ elemUpp n p 1 (v p))).IsTotallyNonnegRect :=
        isTotallyNonnegRect_rangeProdAsc fun p _ hp ↦ isTotallyNonnegRect_elemUpp n p zero_le_one
          ((hv p (Nat.lt_succ_of_lt hp)).2.nonneg (hv p (Nat.lt_succ_of_lt hp)).1)
      have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hrp_cn
        ((isTotallyNonnegRect_elemUpp n d zero_le_one (hv_ps.nonneg hv_nn)).mul
          (B.isTotallyNonnegRect (hpsB.isNonneg hB₀)))
        (refl_step μ _) hm_pert
      rw [Nat.zero_add, ← Matrix.mul_assoc, ← rangeProdAsc_succ_right (Nat.zero_le d)] at hmul
      have hcomp := hmul.trans_stepRelBound hμ0 hμ1 hr_pert
      exact hcomp.mono (stepRelBound_mono_left (le_of_eq (by ring)) hμ0 hμ1)

/-- Floating-point subtraction-free left-absorption of `elimFirstRowInvFactorFrom 1 B₂` into
`B₁`. -/
def absorbRowElimLeftBDFL {n₀ r m : ℕ} (B₂ : BDRep n₀ r ℝ) (B₁ : BDRep r m ℝ) (ρ : RoundEnv) :
    BDRep r m ℝ :=
  if hn₀ : 0 < n₀ then
    foldLeftElemUppAscFL (fun q ↦ if hq : q + 1 < r then B₂.g ⟨0, hn₀⟩ ⟨q + 1, hq⟩ else 0)
      (r - 1) B₁ ρ
  else B₁

theorem absorbRowElimLeftBDFL_isUnitNormalized {n₀ r m : ℕ} (B₂ : BDRep n₀ r ℝ)
    {B₁ : BDRep r m ℝ} (hB₁ : B₁.IsUnitNormalized) (ρ : RoundEnv) :
    (absorbRowElimLeftBDFL B₂ B₁ ρ).IsUnitNormalized := by
  dsimp [absorbRowElimLeftBDFL]; split_ifs
  exacts [foldLeftElemUppAscFL_unit _ (r - 1) ρ hB₁, hB₁]

theorem absorbRowElimLeftBDFL_hasZeroFirstColSubdiag {n₀ r m : ℕ} (B₂ : BDRep n₀ r ℝ)
    {B₁ : BDRep r m ℝ} (hcol : B₁.HasZeroFirstColSubdiag) (ρ : RoundEnv) :
    (absorbRowElimLeftBDFL B₂ B₁ ρ).HasZeroFirstColSubdiag := by
  dsimp [absorbRowElimLeftBDFL]; split_ifs
  exacts [foldLeftElemUppAscFL_firstCol _ (r - 1) ρ hcol, hcol]

/-- Full floating-point specification of `absorbRowElimLeftBDFL`. -/
theorem absorbRowElimLeftBDFL_spec {n₀ r m : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {B₂₀ B₂ : BDRep n₀ r ℝ} (hB₂₀ : B₂₀.IsNonneg) (hps₂ : B₂₀.PosScaled B₂)
    (hbar : B₂.HasUnitFirstRowBarFrom 1)
    {B₁₀ B₁ : BDRep r m ℝ} (hB₁₀ : B₁₀.IsNonneg) (hB₁₀_u : B₁₀.IsUnitNormalized)
    (hps₁ : B₁₀.PosScaled B₁) :
    let res₀ := absorbRowElimLeftBDFL B₂₀ B₁₀ RoundEnv.zero
    let res := absorbRowElimLeftBDFL B₂ B₁ ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = (absorbRowElimLeftBD B₂₀ B₁₀).eval ∧
      res₀.PosScaled res ∧ res.IsNonneg ∧ res.IsUnitNormalized ∧
      HasRelMinorPerturb (stepRelBound ((r - 1) * (60 * (m + 1))) μ)
        (B₂.eval * B₁.eval) ((B₂.zeroFirstRowFrom 1).eval * res.eval) := by
  dsimp only [absorbRowElimLeftBDFL]; split_ifs with hn₀
  · have hv : ∀ q < r - 1,
        0 ≤ (if hq : q + 1 < r then B₂₀.g ⟨0, hn₀⟩ ⟨q + 1, hq⟩ else 0) ∧
          PosScale (if hq : q + 1 < r then B₂₀.g ⟨0, hn₀⟩ ⟨q + 1, hq⟩ else 0)
            (if hq : q + 1 < r then B₂.g ⟨0, hn₀⟩ ⟨q + 1, hq⟩ else 0) := fun q _ ↦ by
      split_ifs with hq; exacts [⟨hB₂₀.2 _ _, hps₂.g_posScale _ _⟩, ⟨le_rfl, .refl 0⟩]
    obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_u, h_pert⟩ :=
      foldLeftElemUppAscFL_spec hμ0 hμ1 (r - 1) ρ hρ hv hB₁₀ hB₁₀_u hps₁
    refine ⟨h0_nn, h0_u, ?_, h_ps, h_nn, h_u, ?_⟩
    · rw [absorbRowElimLeftBD_eval hB₂₀ hB₁₀, h0_ev, elimFirstRowInvFactorFrom_def, Nat.sub_self,
        dite_eq_left hn₀]
    · have hB₂_nn : B₂.IsNonneg := hps₂.isNonneg hB₂₀
      have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
        ((B₂.zeroFirstRowFrom 1).isTotallyNonnegRect (B₂.zeroFirstRowFrom_isNonneg 1 hB₂_nn))
        ((isTotallyNonnegRect_rangeProdAsc fun q _ _ ↦
          isTotallyNonnegRect_elemUpp r q zero_le_one
            (by split_ifs; exacts [hB₂_nn.2 _ _, le_rfl])).mul
          (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀)))
        (refl_step μ (B₂.zeroFirstRowFrom 1).eval) h_pert
      rw [Nat.zero_add] at hmul
      have hlhs :
          (B₂.zeroFirstRowFrom 1).eval *
            (rangeProdAsc 0 (r - 1)
              (fun q ↦ elemUpp r q 1 (if hq : q + 1 < r then B₂.g ⟨0, hn₀⟩ ⟨q + 1, hq⟩ else 0)) *
              B₁.eval) = B₂.eval * B₁.eval := by
        have hinv2 : rangeProdAsc 0 (r - 1)
              (fun q ↦ elemUpp r q 1 (if hq : q + 1 < r then B₂.g ⟨0, hn₀⟩ ⟨q + 1, hq⟩ else 0)) =
            elimFirstRowInvFactorFrom 1 B₂ := by
          rw [elimFirstRowInvFactorFrom_def, Nat.sub_self, dite_eq_left hn₀]
        rw [hinv2, B₂.zeroFirstRowFrom_eval le_rfl hbar, Matrix.mul_assoc B₂.eval,
          ← Matrix.mul_assoc (elimFirstRowFactorFrom 1 B₂), elimFirstRowFactorFrom_mul_inv,
          Matrix.one_mul]
      rwa [hlhs] at hmul
  · have hn0 : n₀ = 0 := by omega
    subst hn0
    have heq0 : (absorbRowElimLeftBD B₂₀ B₁₀).eval = B₁₀.eval := by
      rw [absorbRowElimLeftBD_eval hB₂₀ hB₁₀, elimFirstRowInvFactorFrom_def,
        dite_eq_right (Nat.not_lt_zero 0), Matrix.one_mul]
    have hz2 : (B₂.zeroFirstRowFrom 1).eval = B₂.eval := by ext i j; exact Fin.elim0 i
    rw [heq0, hz2]
    exact ⟨hB₁₀, hB₁₀_u, rfl, hps₁, hps₁.isNonneg hB₁₀, hps₁.sameSign.isUnitNormalized hB₁₀_u,
      hasRelMinorPerturb_of_eq hμ0 hμ1 rfl⟩

end AbsorptionFL

/-! ### 3. Backward-Stable `leftOrthogElimColBDFL` -/

section LeftOrthogElimFL

private lemma PosScale.of_nonneg_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : b = 0 ↔ a = 0) : PosScale a b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [h0.mpr rfl]; exact .refl 0
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm (mt h0.mp ha_pos.ne'))
    exact (posScale_def a b).mpr ⟨b / a, div_pos hb_pos ha_pos, (div_mul_cancel₀ b ha_pos.ne').symm⟩

private lemma givensQRDataFL_backward_y_zero_iff (n k p : ℕ) (hkp : k ≤ p) (hp1 : p + 1 < n)
    {x : ℕ → ℝ} (hx : 0 ≤ x p) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {ρ : RoundEnv}
    (hρ : ρ.BoundedBy μ) :
    let out := givensQRDataFL n k x ρ
    0 < out.yBar p ∧ 0 ≤ out.y p ∧ (out.y p = 0 ↔ x p = 0) := by
  obtain ⟨xBar_b, x_b, ⟨_, hx_rel, hxBar_pos, hx_b_nn⟩, hy_pos, _, hy_rel, _⟩ :=
    givensQRDataFL_backward_spec n k x ρ hμ0 hμ1 hρ
  set out := givensQRDataFL n k x ρ
  set outB := givensQRData n k xBar_b x_b
  have hxp_rel := hx_rel p
  have hx_b_nn_p : 0 ≤ x_b p := hx_b_nn p hx
  have hyBp_pos : 0 < outB.yBar (p + 1) := (hy_pos (p + 1) (by omega) hp1).1
  have hyB_eq : outB.yBar (p + 1) = Real.sqrt (outB.z (p + 1) ^ 2 + x_b p ^ 2) :=
    givensQRData_yBar_of_gt (by omega) hp1 xBar_b x_b
  have hs_eq : outB.s (p + 1) = x_b p / outB.yBar (p + 1) := by
    rw [givensQRData_s_eq, ite_eq_left ⟨by omega, hp1⟩]
    dsimp only; rw [Nat.add_sub_cancel, ← hyB_eq, ite_eq_right hyBp_pos.ne']
  have hyB_out_eq : outB.y p = (x_b p / outB.yBar (p + 1)) * xBar_b p := by
    rw [givensQRData_y_of_lt hkp hp1, hs_eq]
  have hyB_out_nn : 0 ≤ outB.y p := by
    rw [hyB_out_eq]; exact mul_nonneg (div_nonneg hx_b_nn_p hyBp_pos.le) (hxBar_pos p).le
  have hyB_out_zero : outB.y p = 0 ↔ x p = 0 := by
    rw [hyB_out_eq, mul_eq_zero, or_iff_left (hxBar_pos p).ne', div_eq_zero_iff,
      or_iff_left hyBp_pos.ne']
    exact (PosScale.of_relApprox hμ1 hxp_rel).eq_zero_iff
  have hy_rel_p := hy_rel p hkp hp1
  exact ⟨(hy_pos p hkp (by omega)).2, relApprox_nonneg hμ1 hyB_out_nn hy_rel_p,
    (PosScale.of_relApprox hμ1 hy_rel_p).eq_zero_iff.trans hyB_out_zero⟩

lemma givensQRDataFL_posScale (n k : ℕ) {x₀ x : ℕ → ℝ} (hx₀ : ∀ p, 0 ≤ x₀ p)
    (hpsx : ∀ p, PosScale (x₀ p) (x p)) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {ρ : RoundEnv}
    (hρ : ρ.BoundedBy μ) :
    let out₀ := givensQRDataFL n k x₀ RoundEnv.zero
    let outHat := givensQRDataFL n k x ρ
    ∀ p, k ≤ p → p < n →
      0 < out₀.yBar p ∧ 0 < outHat.yBar p ∧
      0 ≤ 1 / out₀.yBar p ∧
      0 ≤ (if p + 1 < n then out₀.y p / out₀.yBar p else 0) ∧
      PosScale (1 / out₀.yBar p) (flDiv 1 (outHat.yBar p) ((ρ.sub p).pert 6)) ∧
      PosScale (if p + 1 < n then out₀.y p / out₀.yBar p else 0)
        (if p + 1 < n then flDiv (outHat.y p) (outHat.yBar p) ((ρ.sub p).pert 7) else 0) := by
  intro out₀ outHat p hkp hpn
  obtain ⟨_, _, _, hy₀_pos, _⟩ := givensQRDataFL_backward_spec n k x₀ RoundEnv.zero hμ0 hμ1
    (RoundEnv.boundedBy_zero hμ0)
  obtain ⟨_, _, _, hy_pos, _⟩ := givensQRDataFL_backward_spec n k x ρ hμ0 hμ1 hρ
  have hyBar₀_pos : 0 < out₀.yBar p := (hy₀_pos p hkp hpn).2
  have hyBar_pos : 0 < outHat.yBar p := (hy_pos p hkp hpn).2
  have hu₀_pos : 0 < 1 / out₀.yBar p := one_div_pos.mpr hyBar₀_pos
  have hu_pos : 0 < flDiv 1 (outHat.yBar p) ((ρ.sub p).pert 6) :=
    flDiv_pos zero_lt_one hyBar_pos ((hρ.sub p).apply 6) hμ1
  refine ⟨hyBar₀_pos, hyBar_pos, hu₀_pos.le, ?_,
    PosScale.of_nonneg_eq_zero_iff hu₀_pos.le hu_pos.le
      ⟨fun h ↦ absurd h hu_pos.ne', fun h ↦ absurd h hu₀_pos.ne'⟩, ?_⟩
  · by_cases hp1 : p + 1 < n
    · rw [ite_eq_left hp1]
      have hy₀ := givensQRDataFL_backward_y_zero_iff n k p hkp hp1 (hx₀ p) hμ0 hμ1
        (RoundEnv.boundedBy_zero hμ0)
      exact div_nonneg hy₀.2.1 hyBar₀_pos.le
    · rw [ite_eq_right hp1]
  · by_cases hp1 : p + 1 < n
    · rw [ite_eq_left hp1, ite_eq_left hp1]
      have hy₀ := givensQRDataFL_backward_y_zero_iff n k p hkp hp1 (hx₀ p) hμ0 hμ1
        (RoundEnv.boundedBy_zero hμ0)
      have hy := givensQRDataFL_backward_y_zero_iff n k p hkp hp1 ((hpsx p).nonneg (hx₀ p))
        hμ0 hμ1 hρ
      have hv₀_nn : 0 ≤ out₀.y p / out₀.yBar p := div_nonneg hy₀.2.1 hyBar₀_pos.le
      have hv_nn : 0 ≤ flDiv (outHat.y p) (outHat.yBar p) ((ρ.sub p).pert 7) :=
        flDiv_nonneg hy.2.1 hyBar_pos.le ((hρ.sub p).apply 7) hμ1
      refine PosScale.of_nonneg_eq_zero_iff hv₀_nn hv_nn ?_
      rw [flDiv_eq_zero_iff ((hρ.sub p).apply 7) hμ1, div_eq_zero_iff,
        or_iff_left hyBar_pos.ne', or_iff_left hyBar₀_pos.ne', hy.2.2, hy₀.2.2]
      exact (hpsx p).eq_zero_iff
    · rw [ite_eq_right hp1, ite_eq_right hp1]; exact .refl 0

/-- Ascending left-multiplication fold of `leftMulElemUppBDFL` on `[c - d, c)` in floating
point. -/
def foldLeftElemUppProdAscFL {n m : ℕ} (c : ℕ) (u v : ℕ → ℝ) :
    ℕ → BDRep n m ℝ → RoundEnv → BDRep n m ℝ
  | 0, B, _ => B
  | d + 1, B, ρ =>
    let p := c - (d + 1)
    leftMulElemUppBDFL p (u p) (v p) (foldLeftElemUppProdAscFL c u v d B (ρ.sub 0)) (ρ.sub 1)

theorem foldLeftElemUppProdAscFL_unit {n m : ℕ} (c : ℕ) (u v : ℕ → ℝ) :
    ∀ d {B : BDRep n m ℝ} (ρ : RoundEnv), B.IsUnitNormalized →
      (foldLeftElemUppProdAscFL c u v d B ρ).IsUnitNormalized
  | 0, _, _, hB => hB
  | d + 1, _, ρ, hB =>
    leftMulElemUppBDFL_isUnitNormalized _ _ _
      (foldLeftElemUppProdAscFL_unit c u v d (ρ.sub 0) hB) (ρ.sub 1)

theorem foldLeftElemUppProdAscFL_firstCol {n m : ℕ} (c : ℕ) (u v : ℕ → ℝ) :
    ∀ d {B : BDRep n m ℝ} (ρ : RoundEnv), B.HasZeroFirstColSubdiag →
      (foldLeftElemUppProdAscFL c u v d B ρ).HasZeroFirstColSubdiag
  | 0, _, _, hcol => hcol
  | d + 1, _, ρ, hcol =>
    (BDRep.hasZeroFirstColSubdiag_def _).mpr fun i j hj hi ↦
      leftMulElemUppBDFL_firstCol_subdiag _ _ _ (ρ.sub 1)
        ((BDRep.hasZeroFirstColSubdiag_def _).mp
          (foldLeftElemUppProdAscFL_firstCol c u v d (ρ.sub 0) hcol)) i j hj hi

theorem foldLeftElemUppProdAscFL_row_lt {n m : ℕ} (c : ℕ) (u v : ℕ → ℝ) :
    ∀ d (B : BDRep n m ℝ) (ρ : RoundEnv) (i : Fin n), (i : ℕ) < c - d → ∀ (j : Fin m),
      (foldLeftElemUppProdAscFL c u v d B ρ).gBar i j = B.gBar i j ∧
        (foldLeftElemUppProdAscFL c u v d B ρ).g i j = B.g i j
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | d + 1, B, ρ, i, hi, j => by
    obtain ⟨h1, h2⟩ := leftMulElemUppBDFL_row_eq_of_lt (c - (d + 1)) (u (c - (d + 1)))
      (v (c - (d + 1))) (foldLeftElemUppProdAscFL c u v d B (ρ.sub 0)) (ρ.sub 1) hi j
    obtain ⟨ih1, ih2⟩ := foldLeftElemUppProdAscFL_row_lt c u v d B (ρ.sub 0) i (by omega) j
    exact ⟨h1.trans ih1, h2.trans ih2⟩

theorem foldLeftElemUppProdAscFL_pos_spec {n m : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (c : ℕ) {u₀ v₀ u v : ℕ → ℝ} :
    ∀ d ≤ c, ∀ (ρ : RoundEnv) {B₀ B : BDRep n m ℝ}, ρ.BoundedBy μ →
      (∀ p, c - d ≤ p → p < c → 0 ≤ u₀ p ∧ 0 ≤ v₀ p ∧ PosScale (u₀ p) (u p) ∧
        PosScale (v₀ p) (v p)) →
      B₀.IsNonneg → B₀.IsUnitNormalized → B₀.PosScaled B →
      let res₀ := foldLeftElemUppProdAscFL c u₀ v₀ d B₀ RoundEnv.zero
      let res := foldLeftElemUppProdAscFL c u v d B ρ
      res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
        res₀.eval = rangeProdAsc (c - d) c (fun p ↦ elemUpp n p (u₀ p) (v₀ p)) * B₀.eval ∧
        res₀.PosScaled res ∧ res.IsNonneg ∧ res.IsUnitNormalized
  | 0, _, _, _, _, _, _, hB₀, hB₀_u, hpsB =>
    ⟨hB₀, hB₀_u, by simp [foldLeftElemUppProdAscFL], hpsB, hpsB.isNonneg hB₀,
      hpsB.sameSign.isUnitNormalized hB₀_u⟩
  | d + 1, hdc, ρ, B₀, B, hρ, huv, hB₀, hB₀_u, hpsB => by
    obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, _⟩ :=
      foldLeftElemUppProdAscFL_pos_spec hμ0 hμ1 c d (by omega) (ρ.sub 0) (hρ.sub 0)
        (fun p h1 h2 ↦ huv p (by omega) h2) hB₀ hB₀_u hpsB
    obtain ⟨hu_nn, hv_nn, hpsu, hpsv⟩ := huv (c - (d + 1)) le_rfl (by omega)
    obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, _⟩ :=
      leftMulElemUppBDFL_spec (c - (d + 1)) hμ0 hμ1 (hρ.sub 1) hu_nn hv_nn hm0_nn hm0_u
        hpsu hpsv hm_ps
    dsimp only [foldLeftElemUppProdAscFL]; rw [RoundEnv.sub_zero, RoundEnv.sub_zero]
    refine ⟨h0_nn, h0_u, ?_, h_ps, h_nn, h_ps.sameSign.isUnitNormalized h0_u⟩
    rw [h0_ev, hm0_ev, rangeProdAsc_succ_left (by omega : c - (d + 1) < c),
      show c - (d + 1) + 1 = c - d by omega, Matrix.mul_assoc]

theorem foldLeftElemUppProdAscFL_rel_spec {n m ku kv : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℕ) {u₀ v₀ u v : ℕ → ℝ} :
    ∀ d ≤ c, ∀ (ρ : RoundEnv) {B : BDRep n m ℝ}, ρ.BoundedBy μ →
      (∀ p, c - d ≤ p → p < c → 0 ≤ u₀ p ∧ 0 ≤ v₀ p ∧
        RelApprox ku μ (u₀ p) (u p) ∧ RelApprox kv μ (v₀ p) (v p)) →
      B.IsNonneg → B.IsUnitNormalized →
      HasRelMinorPerturb (stepRelBound (d * (ku + kv + 60 * (m + 1))) μ)
        (rangeProdAsc (c - d) c (fun p ↦ elemUpp n p (u₀ p) (v₀ p)) * B.eval)
        (foldLeftElemUppProdAscFL c u v d B ρ).eval
  | 0, _, _, _, _, _, _, _ => by
    rw [foldLeftElemUppProdAscFL, Nat.sub_zero, rangeProdAsc_of_le le_rfl, Matrix.one_mul,
      Nat.zero_mul]
    exact refl_step μ _
  | d + 1, hdc, ρ, B, hρ, huv, hB, hB_u => by
    have huv_ps : ∀ p, c - d ≤ p → p < c → 0 ≤ u₀ p ∧ 0 ≤ v₀ p ∧
        PosScale (u₀ p) (u p) ∧ PosScale (v₀ p) (v p) := fun p h1 h2 ↦
      let h := huv p (by omega) h2
      ⟨h.1, h.2.1, .of_relApprox hμ1 h.2.2.1, .of_relApprox hμ1 h.2.2.2⟩
    obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, _⟩ :=
      foldLeftElemUppProdAscFL_pos_spec hμ0 hμ1 c d (by omega) (ρ.sub 0) (hρ.sub 0) huv_ps
        hB hB_u (.refl B)
    have hm_pert := foldLeftElemUppProdAscFL_rel_spec hμ0 hμ1 c d (by omega) (ρ.sub 0)
      (hρ.sub 0) (fun p h1 h2 ↦ huv p (by omega) h2) hB hB_u
    rw [← hm0_ev] at hm_pert
    obtain ⟨hu_nn, hv_nn, hru, hrv⟩ := huv (c - (d + 1)) le_rfl (by omega)
    have hstep := leftMulElemUppBDFL_mul_pert (c - (d + 1)) hμ0 hμ1 (hρ.sub 1) hu_nn hv_nn
      hm0_nn hm0_u (.of_relApprox hμ1 hru) (.of_relApprox hμ1 hrv) hm_ps hru hrv hm_pert
    have hidx : c - (d + 1) + 1 = c - d := by omega
    rw [hm0_ev, ← hidx, ← Matrix.mul_assoc,
      ← rangeProdAsc_succ_left (f := fun p ↦ elemUpp n p (u₀ p) (v₀ p))
        (by omega : c - (d + 1) < c)] at hstep
    refine hstep.mono (stepRelBound_mono_left (le_of_eq (by ring)) hμ0 hμ1)

private theorem elemLow_mul_elemLow_inv {n p : ℕ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    elemLow n p a (-b) * elemLow n p (1 / a) (b / a) = 1 := by
  ext i j
  rw [elemLow_mul_apply, Matrix.one_apply]
  have hi := i.2; have hj := j.2
  simp only [elemLow_def, bilow_apply]
  by_cases hip : (i : ℕ) = p
  · rw [ite_eq_left hip]
    by_cases hjp : (j : ℕ) = p
    · rw [ite_eq_left (hip.trans hjp.symm), ite_eq_left ⟨by omega, by omega⟩,
        ite_eq_left (Fin.ext (hip.trans hjp.symm)), mul_one_div_cancel ha]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fun e ↦ hjp ((congrArg Fin.val e).symm.trans hip)), mul_zero]
  · rw [ite_eq_right hip]; by_cases hip1 : (i : ℕ) = p + 1
    · rw [dite_eq_left hip1]; by_cases hjp : (j : ℕ) = p
      · rw [ite_eq_left hjp.symm, ite_eq_left ⟨le_rfl, lt_add_one p⟩,
          ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩,
          ite_eq_right (fun e ↦ by have := congrArg Fin.val e; omega)]
        field_simp [ha]; ring
      · by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left rfl, mul_zero, zero_add]
        · have hij' : (i : ℕ) ≠ (j : ℕ) := fun e ↦ hij (Fin.ext e)
          rw [ite_eq_right hij', ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right hij, mul_zero, zero_add]
    · rw [dite_eq_right hip1]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
      · have hij' : (i : ℕ) ≠ (j : ℕ) := fun e ↦ hij (Fin.ext e)
        rw [ite_eq_right hij', ite_eq_right (by omega), ite_eq_right hij]

theorem bilow_mul_rangeProdDesc_elemLow_inv {n a b : ℕ} {xBar x : ℕ → ℝ}
    (hxBar : ∀ p, a ≤ p → p < b → xBar p ≠ 0) :
    bilow n a b xBar (fun p ↦ -x p) *
      rangeProdDesc a b (fun p ↦ elemLow n p (1 / xBar p) (x p / xBar p)) = 1 := by
  rw [bilow_eq_rangeProdAsc]
  have aux : ∀ d, a + d ≤ b →
      rangeProdAsc a (a + d) (fun p ↦ elemLow n p (xBar p) (-x p)) *
        rangeProdDesc a (a + d) (fun p ↦ elemLow n p (1 / xBar p) (x p / xBar p)) = 1 :=
    fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        intro hd
        rw [Nat.add_succ, rangeProdAsc_succ_right (Nat.le_add_right a d),
          rangeProdDesc_succ_right (Nat.le_add_right a d), Matrix.mul_assoc,
          ← Matrix.mul_assoc (elemLow n (a + d) _ _),
          elemLow_mul_elemLow_inv (hxBar (a + d) (Nat.le_add_right a d) hd), Matrix.one_mul,
          ih (Nat.le_of_succ_le hd)]
  rcases le_or_gt b a with hba | _
  · simp [hba]
  · have h := aux (b - a) (by omega); rwa [show a + (b - a) = b by omega] at h

/-- Floating-point subtraction-free left orthogonal first-column elimination (`eq:def2`). -/
def leftOrthogElimColBDFL {n m : ℕ} (B : BDRep n m ℝ) (ρ : RoundEnv) : BDRep n m ℝ :=
  if hm : 0 < m then
    let x : ℕ → ℝ := fun p ↦ if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0
    let out := givensQRDataFL n 0 x (ρ.sub 0)
    let uHat : ℕ → ℝ := fun p ↦ flDiv 1 (out.yBar p) (((ρ.sub 0).sub p).pert 6)
    let vHat : ℕ → ℝ := fun p ↦
      if p + 1 < n then flDiv (out.y p) (out.yBar p) (((ρ.sub 0).sub p).pert 7) else 0
    foldLeftElemUppProdAscFL n uHat vHat n B.zeroFirstCol (ρ.sub 1)
  else B

theorem leftOrthogElimColBDFL_isUnitNormalized {n m : ℕ} {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (leftOrthogElimColBDFL B ρ).IsUnitNormalized := by
  dsimp [leftOrthogElimColBDFL]; split_ifs
  exacts [foldLeftElemUppProdAscFL_unit n _ _ n (ρ.sub 1) (B.zeroFirstCol_isUnitNormalized hB), hB]

/-- Full backward-stability specification of `leftOrthogElimColBDFL`. -/
theorem leftOrthogElimColBDFL_spec {n m : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {B₀ B : BDRep n m ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsB : B₀.PosScaled B) (hbar : B.HasUnitFirstColBar) :
    let res₀ := leftOrthogElimColBDFL B₀ RoundEnv.zero
    let res := leftOrthogElimColBDFL B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
      (∃ G₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ, res₀.eval = G₀ᵀ * B₀.eval) ∧
      res₀.PosScaled res ∧ res.IsNonneg ∧ res.IsUnitNormalized ∧ res.HasZeroFirstColSubdiag ∧
      ∃ G_back ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ M_back : Matrix (Fin n) (Fin m) ℝ,
        M_back.IsTotallyNonnegRect ∧ (G_backᵀ * M_back).IsTotallyNonnegRect ∧
        HasRelMinorPerturb (stepRelBound (6 * n) μ) M_back B.eval ∧
        HasRelMinorPerturb (stepRelBound (72 * n * (m + 1)) μ) (G_backᵀ * M_back) res.eval := by
  have hB : B.IsNonneg := hpsB.isNonneg hB₀
  have hB_u : B.IsUnitNormalized := hpsB.sameSign.isUnitNormalized hB₀_u
  have hbar₀ : B₀.HasUnitFirstColBar := hpsB.hasUnitFirstColBar_iff.mp hbar
  dsimp only [leftOrthogElimColBDFL]; split_ifs with hm
  · simp only [RoundEnv.sub_zero, RoundEnv.zero_pert]
    let x₀ : ℕ → ℝ := fun p ↦ if hp : p + 1 < n then B₀.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0
    let x : ℕ → ℝ := fun p ↦ if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0
    have hx₀ : ∀ p, 0 ≤ x₀ p := fun p ↦ by
      dsimp [x₀]; split_ifs; exacts [hB₀.2 _ _, le_rfl]
    have hx : ∀ p, 0 ≤ x p := fun p ↦ by
      dsimp [x]; split_ifs; exacts [hB.2 _ _, le_rfl]
    have hpsx : ∀ p, PosScale (x₀ p) (x p) := fun p ↦ by
      dsimp [x₀, x]; split_ifs with hp; exacts [hpsB.g_posScale _ _, .refl 0]
    have hps_qr := givensQRDataFL_posScale n 0 hx₀ hpsx hμ0 hμ1 (hρ.sub 0)
    have hzeq := givensQRDataFL_zero_eq n 0 x₀
    let out₀ := givensQRDataFL n 0 x₀ RoundEnv.zero
    let outHat := givensQRDataFL n 0 x (ρ.sub 0)
    let u₀ : ℕ → ℝ := fun p ↦ flDiv 1 (out₀.yBar p) 0
    let v₀ : ℕ → ℝ := fun p ↦
      if p + 1 < n then flDiv (out₀.y p) (out₀.yBar p) 0 else 0
    let uHat : ℕ → ℝ := fun p ↦ flDiv 1 (outHat.yBar p) (((ρ.sub 0).sub p).pert 6)
    let vHat : ℕ → ℝ := fun p ↦
      if p + 1 < n then flDiv (outHat.y p) (outHat.yBar p) (((ρ.sub 0).sub p).pert 7) else 0
    have hu₀_eq : ∀ p, p < n → u₀ p = 1 / (givensQRData n 0 (fun _ ↦ 1) x₀).yBar p := fun p hpn ↦ by
      dsimp [u₀]; rw [flDiv_zero_pert, hzeq.2.1 p (Nat.zero_le p) hpn]
    have hv₀_eq : ∀ p, p < n → v₀ p = (givensQRData n 0 (fun _ ↦ 1) x₀).y p /
        (givensQRData n 0 (fun _ ↦ 1) x₀).yBar p := fun p hpn ↦ by
      dsimp [v₀]; rw [hzeq.2.1 p (Nat.zero_le p) hpn]
      by_cases hp1 : p + 1 < n
      · rw [ite_eq_left hp1, flDiv_zero_pert, hzeq.2.2.1 p (Nat.zero_le p) hp1]
      · rw [ite_eq_right hp1, show p = n - 1 by omega, givensQRData_y_last, zero_div]
    obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_u⟩ :=
      foldLeftElemUppProdAscFL_pos_spec hμ0 hμ1 n (u₀ := u₀) (v₀ := v₀) (u := uHat) (v := vHat)
        n le_rfl (ρ.sub 1) (hρ.sub 1)
        (fun p _ hpn ↦ by
          have hp := hps_qr p (Nat.zero_le p) hpn
          refine ⟨by change 0 ≤ flDiv 1 (out₀.yBar p) 0; rw [flDiv_zero_pert]; exact hp.2.2.1,
            by change 0 ≤ if p + 1 < n then flDiv (out₀.y p) (out₀.yBar p) 0 else 0
               simp only [flDiv_zero_pert]; exact hp.2.2.2.1,
            ?_, ?_⟩
          · change PosScale (flDiv 1 (out₀.yBar p) 0) _
            rw [flDiv_zero_pert]; exact hp.2.2.2.2.1
          · change PosScale (if p + 1 < n then flDiv (out₀.y p) (out₀.yBar p) 0 else 0) _
            simp only [flDiv_zero_pert]; exact hp.2.2.2.2.2)
        (B₀.zeroFirstCol_isNonneg hB₀) (B₀.zeroFirstCol_isUnitNormalized hB₀_u)
        hpsB.zeroFirstCol
    have h0_eval_eq : ∃ G₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        (foldLeftElemUppProdAscFL n u₀ v₀ n B₀.zeroFirstCol RoundEnv.zero).eval =
          G₀ᵀ * B₀.eval := by
      refine ⟨givensQROrthogonal n 0 (fun _ ↦ 1) x₀,
        givensQROrthogonal_mem_orthogonalGroup n 0 _ _, ?_⟩
      rw [h0_ev, Nat.sub_self, rangeProdAsc_congr (g := fun p ↦ elemUpp n p
          (1 / (givensQRData n 0 (fun _ ↦ 1) x₀).yBar p)
          ((givensQRData n 0 (fun _ ↦ 1) x₀).y p /
            (givensQRData n 0 (fun _ ↦ 1) x₀).yBar p))
        fun p _ hpn ↦ by rw [hu₀_eq p hpn, hv₀_eq p hpn]]
      rw [← givensQRInvProd_def]
      have helim : elimFirstColFactor B₀ = bilow n 0 n (fun _ ↦ 1) (fun p ↦ -x₀ p) := by
        rw [elimFirstColFactor_def, dite_eq_left hm]; ext i j
        rw [bilow_apply, bilow_apply]; have := i.2; have := j.2
        by_cases hij : (i : ℕ) = (j : ℕ)
        · rw [ite_eq_left hij, ite_eq_left hij]
          split_ifs <;> rfl
        · rw [ite_eq_right hij, ite_eq_right hij]
          by_cases hsub : (i : ℕ) = (j : ℕ) + 1
          · rw [ite_eq_left ⟨hsub, Nat.zero_le _, by omega⟩,
              ite_eq_left ⟨hsub, Nat.zero_le _, j.2⟩, dite_eq_left (by omega)]
            simp [x₀, show (j : ℕ) + 1 < n by omega]
          · rw [ite_eq_right (fun h ↦ hsub h.1), ite_eq_right (fun h ↦ hsub h.1)]
      have hy_ne : ∀ p, 0 ≤ p → p < n →
          (givensQRData n 0 (fun _ ↦ 1) x₀).yBar p ≠ 0 := fun p _ hpn ↦
        ((givensQRData_yBar_pos (n := n) (k := 0) (x := x₀)
          (fun _ _ _ ↦ zero_lt_one)).2 p (Nat.zero_le p) hpn).ne'
      rw [transpose_givensQROrthogonal_eq hy_ne, Matrix.mul_assoc, ← helim,
        ← B₀.zeroFirstCol_eval hbar₀]
    refine ⟨h0_nn, h0_u, h0_eval_eq, h_ps, h_nn, h_u,
      foldLeftElemUppProdAscFL_firstCol n uHat vHat n (ρ.sub 1)
        (B.zeroFirstCol_hasZeroFirstColSubdiag hbar), ?_⟩
    obtain ⟨xBar_back, x_back, ⟨hxBar_rel, hx_rel, hxBar_pos, hx_back_nn⟩,
        hy_pos, _, _, huv_rel⟩ := givensQRDataFL_backward_spec n 0 x (ρ.sub 0) hμ0 hμ1 (hρ.sub 0)
    set outBack := givensQRData n 0 xBar_back x_back
    set G_back := givensQROrthogonal n 0 xBar_back x_back
    set M_back := rangeProdDesc 0 n (fun p ↦ elemLow n p (1 / xBar_back p)
      (x_back p / xBar_back p)) * B.zeroFirstCol.eval
    have hM_cn : M_back.IsTotallyNonnegRect :=
      (isTotallyNonnegRect_rangeProdDesc fun p _ _ ↦
        isTotallyNonnegRect_elemLow n p (div_nonneg zero_le_one (hxBar_pos p).le)
          (div_nonneg (hx_back_nn p (hx p)) (hxBar_pos p).le)).mul
        (B.zeroFirstCol.isTotallyNonnegRect (B.zeroFirstCol_isNonneg hB))
    have hM_pert : HasRelMinorPerturb (stepRelBound (6 * n) μ) M_back B.eval := by
      have hrp := hasRelMinorPerturb_rangeProdDesc_elemLow_back (n := n) (k := 0) hμ0 hμ1
        (fun p _ _ ↦ hx p) (fun p _ _ ↦ hxBar_pos p) (fun p _ _ ↦ hxBar_rel p)
        (fun p _ _ ↦ hx_rel p)
      rw [Nat.sub_zero] at hrp
      have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
        (isTotallyNonnegRect_rangeProdDesc fun p _ _ ↦
          isTotallyNonnegRect_elemLow n p (div_nonneg zero_le_one (hxBar_pos p).le)
            (div_nonneg (hx_back_nn p (hx p)) (hxBar_pos p).le))
        (B.zeroFirstCol.isTotallyNonnegRect (B.zeroFirstCol_isNonneg hB))
        hrp (refl_step μ B.zeroFirstCol.eval)
      rw [Nat.add_zero] at hmul
      have hev_B :
          rangeProdDesc 0 n (fun p ↦ elemLow n p 1 (x p)) * B.zeroFirstCol.eval = B.eval := by
        have helim_inv : rangeProdDesc 0 n (fun p ↦ elemLow n p 1 (x p)) =
            elimFirstColInvFactor B := by
          rw [elimFirstColInvFactor_def, dite_eq_left hm]
          cases n with
          | zero => simp
          | succ n' =>
            rw [Nat.succ_sub_one, rangeProdDesc_succ_right (Nat.zero_le n')]
            have hxn' : x n' = 0 := by dsimp [x]; exact dite_eq_right (lt_irrefl _)
            have heq1 : elemLow (n' + 1) n' 1 (x n') = 1 := by
              rw [hxn']; ext i j; rw [elemLow_def, bilow_apply, Matrix.one_apply]
              by_cases hij : (i : ℕ) = (j : ℕ)
              · rw [ite_eq_left hij, ite_eq_left (Fin.ext hij)]; split_ifs <;> rfl
              · rw [ite_eq_right hij, ite_eq_right (fun e ↦ hij (congrArg Fin.val e))]
                split_ifs <;> rfl
            rw [heq1, Matrix.one_mul]
        rw [helim_inv, B.zeroFirstCol_eval hbar, ← Matrix.mul_assoc, elimFirstColInvFactor_mul_self,
          Matrix.one_mul]
      rwa [hev_B] at hmul
    have hG_back_mul :
        G_backᵀ * M_back = givensQRInvProd n 0 xBar_back x_back * B.zeroFirstCol.eval := by
      rw [transpose_givensQROrthogonal_eq (fun p hkp hpn ↦ (hy_pos p hkp hpn).1.ne')]
      dsimp [M_back]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (bilow n 0 n xBar_back (fun p ↦ -x_back p)),
        bilow_mul_rangeProdDesc_elemLow_inv (fun p _ _ ↦ (hxBar_pos p).ne'), Matrix.one_mul]
    have hy_nn := givensQRData_nonneg (n := n) (k := 0) (fun q _ _ ↦ (hxBar_pos q).le)
      (fun q _ _ ↦ hx_back_nn q (hx q))
    have hGM_cn : (G_backᵀ * M_back).IsTotallyNonnegRect := by
      rw [hG_back_mul, givensQRInvProd_def]
      refine (isTotallyNonnegRect_rangeProdAsc fun p _ hpn ↦ ?_).mul
        (B.zeroFirstCol.isTotallyNonnegRect (B.zeroFirstCol_isNonneg hB))
      have hyB_pos := (hy_pos p (Nat.zero_le p) hpn).1
      refine isTotallyNonnegRect_elemUpp n p (div_nonneg zero_le_one hyB_pos.le) ?_
      rcases lt_or_ge (p + 1) n with hp1 | _
      · exact div_nonneg (hy_nn.2.2.1 p (Nat.zero_le p) hp1) hyB_pos.le
      · rw [show p = n - 1 by omega, givensQRData_y_last, zero_div]
    have hfold_rel := foldLeftElemUppProdAscFL_rel_spec (ku := 4) (kv := 8) hμ0 hμ1 n n le_rfl
      (ρ.sub 1) (hρ.sub 1) (fun p _ hpn ↦ by
        obtain ⟨hru, hrv⟩ := huv_rel p (Nat.zero_le p) hpn
        have hyB_pos := (hy_pos p (Nat.zero_le p) hpn).1
        have hu_nn : 0 ≤ 1 / outBack.yBar p := div_nonneg zero_le_one hyB_pos.le
        have hv_nn : 0 ≤ outBack.y p / outBack.yBar p := by
          rcases lt_or_ge (p + 1) n with hp1 | _
          · exact div_nonneg (hy_nn.2.2.1 p (Nat.zero_le p) hp1) hyB_pos.le
          · rw [show p = n - 1 by omega, givensQRData_y_last, zero_div]
        exact ⟨hu_nn, hv_nn, hru, hrv⟩)
      (B.zeroFirstCol_isNonneg hB) (B.zeroFirstCol_isUnitNormalized hB_u)
    rw [Nat.sub_self, ← givensQRInvProd_def, ← hG_back_mul] at hfold_rel
    refine ⟨G_back, givensQROrthogonal_mem_orthogonalGroup n 0 xBar_back x_back, M_back, hM_cn,
      hGM_cn, hM_pert, hfold_rel.mono (stepRelBound_mono_left ?_ hμ0 hμ1)⟩
    have h72 : 4 + 8 + 60 * (m + 1) ≤ 72 * (m + 1) := by omega
    calc n * (4 + 8 + 60 * (m + 1)) ≤ n * (72 * (m + 1)) := Nat.mul_le_mul_left n h72
      _ = 72 * n * (m + 1) := by ring
  · have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨hB₀, hB₀_u, ⟨1, OneMemClass.one_mem _, by rw [transpose_one, Matrix.one_mul]⟩,
      hpsB, hB, hB_u,
      (BDRep.hasZeroFirstColSubdiag_def _).mpr fun _ j ↦ Fin.elim0 j,
      1, OneMemClass.one_mem _, B.eval, B.isTotallyNonnegRect hB, ?_,
      hasRelMinorPerturb_of_eq hμ0 hμ1 rfl, ?_⟩
    · rw [transpose_one, Matrix.one_mul]; exact B.isTotallyNonnegRect hB
    · rw [transpose_one, Matrix.one_mul]; exact hasRelMinorPerturb_of_eq hμ0 hμ1 rfl

/-- Stage singular-value and rank theorem for `leftOrthogElimColBDFL` (two-factor with optional
right factor `R_trail`). -/
theorem leftOrthogElimColBDFL_twoFactor_stage_sv {n₀ n_K t n' r' m' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (h2Nμ : 2 * ((78 * n' * (r' + 1) : ℕ) : ℝ) * μ < 1)
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    {B₂₀ B₂ : BDRep n' r' ℝ} (hB₂₀ : B₂₀.IsNonneg) (hB₂₀_u : B₂₀.IsUnitNormalized)
    (hps₂ : B₂₀.PosScaled B₂) (hbar : B₂.HasUnitFirstColBar)
    {R_trail : Matrix (Fin r') (Fin m') ℝ} (hR_cn : R_trail.IsTotallyNonnegRect) :
    let B₂_out := leftOrthogElimColBDFL B₂ ρ
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂.eval * R_trail)
    let M_out := deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂_out.eval * R_trail)
    M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K),
      SVRelApprox (78 * n' * (r' + 1)) μ
        ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  intro B₂_out M_in M_out
  obtain ⟨_, _, _, _, _, _, _, G_back, hG, M_back, hM_cn, hGM_cn, hM_B, hGM_out⟩ :=
    leftOrthogElimColBDFL_spec hμ0 hμ1 hρ hB₂₀ hB₂₀_u hps₂ hbar
  have h1_pert := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hM_cn hR_cn hM_B
    (refl_step μ R_trail)
  rw [Nat.add_zero] at h1_pert
  have h6le : 6 * n' ≤ 78 * n' * (r' + 1) := by
    have h1 : 6 * n' ≤ 6 * n' * (r' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r')
    exact h1.trans (Nat.mul_le_mul_right (r' + 1) (by omega))
  have h2N1 : 2 * ((6 * n' : ℕ) : ℝ) * μ < 1 := by
    have hle : ((6 * n' : ℕ) : ℝ) ≤ ((78 * n' * (r' + 1) : ℕ) : ℝ) := by exact_mod_cast h6le
    nlinarith
  obtain ⟨hrank1, hsv1⟩ := sv_rank_of_minor_pert hμ0 hμ1 h2N1 htn htm hd he
    (hM_cn.mul hR_cn) h1_pert
  have h_orth := deflateStageMatrix_orthog_left_sv_rank htn htm d e (M_back * R_trail) hG
  rw [← Matrix.mul_assoc] at h_orth
  have h2_pert := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hGM_cn hR_cn hGM_out
    (refl_step μ R_trail)
  rw [Nat.add_zero] at h2_pert
  have h2N2 : 2 * ((72 * n' * (r' + 1) : ℕ) : ℝ) * μ < 1 := by
    have hle : ((72 * n' * (r' + 1) : ℕ) : ℝ) ≤ ((78 * n' * (r' + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right (r' + 1) (by omega : 72 * n' ≤ 78 * n'))
    nlinarith
  obtain ⟨hrank2, hsv2⟩ := sv_rank_of_minor_pert hμ0 hμ1 h2N2 htn htm hd he
    (hGM_cn.mul hR_cn) h2_pert
  refine ⟨hrank2.trans (h_orth.1.trans hrank1.symm), fun i ↦ ?_⟩
  have hs1 := (hsv1 i).symm h2N1
  rw [← h_orth.2] at hs1
  have hsum : 6 * n' + 72 * n' * (r' + 1) ≤ 78 * n' * (r' + 1) := by
    have h1 : 6 * n' ≤ 6 * n' * (r' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r')
    have h2 : 6 * n' * (r' + 1) + 72 * n' * (r' + 1) = 78 * n' * (r' + 1) := by ring
    omega
  have h2Nsum : 2 * ((6 * n' + 72 * n' * (r' + 1) : ℕ) : ℝ) * μ < 1 := by
    have hle : ((6 * n' + 72 * n' * (r' + 1) : ℕ) : ℝ) ≤ ((78 * n' * (r' + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum
    nlinarith
  exact (hs1.trans hμ0 h2Nsum (hsv2 i)).mono hsum hμ0 h2Nμ

/-- Single-factor stage singular-value and rank specialization of
`leftOrthogElimColBDFL_twoFactor_stage_sv`. -/
theorem leftOrthogElimColBDFL_stage_sv {n₀ n_K t n' m' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (h2Nμ : 2 * ((78 * n' * (m' + 1) : ℕ) : ℝ) * μ < 1)
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    {B₀ B : BDRep n' m' ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsB : B₀.PosScaled B) (hbar : B.HasUnitFirstColBar) :
    let B_out := leftOrthogElimColBDFL B ρ
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval
    let M_out := deflateStageMatrix n₀ n_K t n' m' htn htm d e B_out.eval
    M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K),
      SVRelApprox (78 * n' * (m' + 1)) μ
        ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  have h1_cn : (1 : Matrix (Fin m') (Fin m') ℝ).IsTotallyNonnegRect :=
    isTotallyNonnegRect_one m'
  simpa only [Matrix.mul_one] using
    leftOrthogElimColBDFL_twoFactor_stage_sv hμ0 hμ1 hρ h2Nμ htn htm hd he hB₀ hB₀_u hpsB hbar
      h1_cn

end LeftOrthogElimFL

end
end Papers.arxiv_2510_10502

