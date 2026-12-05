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

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floating-Point Right Orthogonal Post-Second-Entry Row Elimination

Floating-point subtraction-free right orthogonal post-second-entry row elimination
`rightOrthogElimRowAfterSecondBDFL`, structural invariants, backward-stability
bounds, and `deflateStageMatrix` singular-value/rank bounds (`arXiv:2510.10502v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.rightOrthogElimRowAfterSecondBDFL`,
  `...isUnitNormalized`, `...firstCol_eq`, `...hasZeroFirstColSubdiag`, `...g_zero_zero`,
  `...firstRow_superdiag`: definition and structural invariants.
* `Papers.arxiv_2510_10502.rightOrthogElimRowAfterSecondBDFL_spec`: exact `RoundEnv.zero`
  orthogonal action, `PosScaled` invariance, and backward-stability compound-minor bounds.
* `Papers.arxiv_2510_10502.rightOrthogElimRowAfterSecondBDFL_twoFactor_stage_sv`,
  `Papers.arxiv_2510_10502.rightOrthogElimRowAfterSecondBDFL_stage_sv`: `SVRelApprox` and
  rank preservation at `deflateStageMatrix`.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.2
  (`\label{def3}`, lines 715–739) and Section 4.3 (lines 853–908).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset
open FloatingPoint (flAdd flMul flAdd_def flMul_def)

noncomputable section

/-! ### 1. Elementary Matrix Commutation and Floating-Point Helpers -/

section Helpers

private theorem elemUpp_one_zero (n p : ℕ) (R : Type*) [Zero R] [One R] :
    elemUpp n p (1 : R) 0 = 1 := by
  ext i j; rw [elemUpp_def, biupp_apply, Matrix.one_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_left (Fin.ext hij)]; split_ifs <;> rfl
  · rw [ite_eq_right hij, ite_eq_right (fun e ↦ hij (congrArg Fin.val e))]; split_ifs <;> rfl

private theorem elemUpp_zero_mul_elemLow_comm {m p : ℕ} (hp : 1 ≤ p) {R : Type*} [CommSemiring R]
    (g u v : R) :
    elemUpp m 0 1 g * elemLow m p u v =
      elemLow m p u v * elemUpp m 0 1 (if p = 1 then g * u else g) := by
  let w := if p = 1 then g * u else g
  rw [show elemLow m p u v * elemUpp m 0 1 w = (elemLow m 0 1 w * (elemLow m p u v)ᵀ)ᵀ by
    rw [Matrix.transpose_mul, transpose_transpose, transpose_elemLow]]
  ext i j; simp only [elemUpp_def, elemLow_def, transpose_apply]
  rw [biupp_mul_apply, bilow_mul_apply, ite_self, ite_self, one_mul, one_mul]
  have h10 : ∀ (h1 : 1 < m) (k : Fin m),
      g * bilow m p (p + 1) (fun _ ↦ u) (fun _ ↦ v) ⟨1, h1⟩ k = if (k : ℕ) = 1 then w else 0 :=
    fun h1 k ↦ by
      rw [bilow_apply]; have := k.2; dsimp only
      by_cases hk1 : (k : ℕ) = 1
      · rw [ite_eq_left (by omega), ite_eq_left hk1]; dsimp [w]
        by_cases hp1 : p = 1
        · rw [ite_eq_left (by omega), ite_eq_left hp1]
        · rw [ite_eq_right (by omega), ite_eq_right hp1, mul_one]
      · rw [ite_eq_right hk1, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  have h01 : ∀ (k : Fin m) (hm0 : 0 < m),
      w * bilow m p (p + 1) (fun _ ↦ u) (fun _ ↦ v) k ⟨0, hm0⟩ = if (k : ℕ) = 0 then w else 0 :=
    fun k hm0 ↦ by
      rw [bilow_apply]; dsimp only; by_cases hk0 : (k : ℕ) = 0
      · rw [ite_eq_left hk0, ite_eq_left hk0, ite_eq_right (by omega), mul_one]
      · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right (by omega), mul_zero]
  have h0 : ∀ k : ℕ, (0 ≤ k ∧ k < 0 + 1) ↔ k = 0 := fun _ ↦ by omega
  simp only [transpose_apply, h0]; have := i.2; have := j.2
  have hlhs : (if h : (i : ℕ) + 1 < m then (if (i : ℕ) = 0 then g else 0) *
      bilow m p (p + 1) (fun _ ↦ u) (fun _ ↦ v) ⟨(i : ℕ) + 1, h⟩ j else 0) =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then w else 0 := by
    by_cases hi0 : (i : ℕ) = 0
    · by_cases hm1 : 1 < m
      · rw [dite_eq_left (by omega), ite_eq_left hi0]; simpa [hi0] using h10 hm1 j
      · rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    · simp [hi0]
  have hrhs' : (if h : 0 < (j : ℕ) then (if (j : ℕ) - 1 = 0 then w else 0) *
      bilow m p (p + 1) (fun _ ↦ u) (fun _ ↦ v) i ⟨(j : ℕ) - 1, by omega⟩ else 0) =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then w else 0 := by
    by_cases hj1 : (j : ℕ) = 1
    · rw [dite_eq_left (by omega), ite_eq_left (by omega)]; simpa [hj1] using h01 i j.pos
    · rw [ite_eq_right (show ¬((i : ℕ) = 0 ∧ (j : ℕ) = 1) from fun h ↦ hj1 h.2)]
      split_ifs <;> first | omega | simp
  rw [hlhs, hrhs']

private theorem elemUpp_zero_mul_rangeProdDesc_elemLow {m : ℕ} (hm : 2 ≤ m) {R : Type*}
    [CommSemiring R] (g : R) (u v : ℕ → R) :
    elemUpp m 0 1 g * rangeProdDesc 1 m (fun p ↦ elemLow m p (u p) (v p)) =
      rangeProdDesc 1 m (fun p ↦ elemLow m p (u p) (v p)) * elemUpp m 0 1 (g * u 1) := by
  have hge2 : ∀ d, elemUpp m 0 1 g * rangeProdDesc 2 (2 + d) (fun p ↦ elemLow m p (u p) (v p)) =
      rangeProdDesc 2 (2 + d) (fun p ↦ elemLow m p (u p) (v p)) * elemUpp m 0 1 g := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, rangeProdDesc_succ_right (Nat.le_add_right 2 d), ← Matrix.mul_assoc,
        elemUpp_zero_mul_elemLow_comm (by omega), ite_eq_right (by omega), Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  have h2m := hge2 (m - 2); rw [show 2 + (m - 2) = m by omega] at h2m
  rw [rangeProdDesc_succ_left (by omega : 1 < m), ← Matrix.mul_assoc, h2m, Matrix.mul_assoc,
    elemUpp_zero_mul_elemLow_comm le_rfl, ite_eq_left rfl, ← Matrix.mul_assoc]

private theorem eval_eq_zeroFirstRowFrom_one_mul_elemUpp {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {R : Type*} [CommRing R] {M : BDRep n m R} (hbar1 : M.HasUnitFirstRowBarFrom 1)
    (h2 : M.HasZeroFirstRowSuperdiagFrom 2) :
    M.eval = (M.zeroFirstRowFrom 1).eval * elemUpp m 0 1 (M.g ⟨0, hn⟩ ⟨1, by omega⟩) := by
  have hinv : elimFirstRowInvFactorFrom 1 M = elemUpp m 0 1 (M.g ⟨0, hn⟩ ⟨1, by omega⟩) := by
    rw [BDRep.hasZeroFirstRowSuperdiagFrom_def] at h2
    rw [elimFirstRowInvFactorFrom_def, dite_eq_left hn, Nat.sub_self,
      rangeProdAsc_succ_left (by omega : 0 < m - 1),
      rangeProdAsc_congr (g := fun _ ↦ 1) fun q hq1 _ ↦ by
        split_ifs with hq
        · rw [(h2 ⟨0, hn⟩ ⟨q + 1, hq⟩ rfl (show 2 ≤ q + 1 by omega)).2, elemUpp_one_zero]
        · exact elemUpp_one_zero m q R,
      rangeProdAsc_one, Matrix.mul_one, dite_eq_left (by omega)]
  rw [← Matrix.mul_one M.eval, ← elimFirstRowFactorFrom_mul_inv 1 M, ← Matrix.mul_assoc,
    ← M.zeroFirstRowFrom_eval le_rfl hbar1, hinv]

private theorem zeroFirstRowFrom_two_eval {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {R : Type*}
    [CommRing R] {B : BDRep n m R} (hbar : B.HasUnitFirstRowBarFrom 1) :
    (B.zeroFirstRowFrom 2).eval =
      (B.zeroFirstRowFrom 1).eval * elemUpp m 0 1 (B.g ⟨0, hn⟩ ⟨1, by omega⟩) := by
  have hzf1 : (B.zeroFirstRowFrom 2).zeroFirstRowFrom 1 = B.zeroFirstRowFrom 1 := by
    ext i j; · simp
    simp only [BDRep.zeroFirstRowFrom_g]; split_ifs <;> first | rfl | (exfalso; omega)
  have hbar2 : B.HasUnitFirstRowBarFrom 2 := (BDRep.hasUnitFirstRowBarFrom_def 2 B).mpr
    fun i j hi hj2 ↦ (BDRep.hasUnitFirstRowBarFrom_def 1 B).mp hbar i j hi (by omega)
  rw [eval_eq_zeroFirstRowFrom_one_mul_elemUpp hn hm ((BDRep.hasUnitFirstRowBarFrom_def 1 _).mpr
      fun i j hi hj1 ↦ by simpa [BDRep.zeroFirstRowFrom_gBar] using
        (BDRep.hasUnitFirstRowBarFrom_def 1 B).mp hbar i j hi hj1)
      (B.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom 2 hbar2), hzf1]
  simp only [BDRep.zeroFirstRowFrom_g]; rw [ite_eq_right (by simp)]

private lemma eval_update01_mid {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (B_mid : BDRep n m ℝ)
    (v : Fin n → Fin m → ℝ) (hcol : ∀ i : Fin m, ∀ j : Fin n, (j : ℕ) = 0 → 1 ≤ (i : ℕ) →
      B_mid.transpose.gBar i j = 1 ∧ B_mid.transpose.g i j = 0) :
    ({ gBar := B_mid.gBar, g := of fun i j ↦
         if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then v i j else B_mid.g i j } : BDRep n m ℝ).eval =
      B_mid.eval * elemUpp m 0 1 (v ⟨0, hn⟩ ⟨1, by omega⟩) := by
  let R : BDRep n m ℝ := ⟨B_mid.gBar, of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then v i j else B_mid.g i j⟩
  have hzf : R.zeroFirstRowFrom 1 = B_mid := by
    ext i j; · rw [BDRep.zeroFirstRowFrom_gBar]
    rw [BDRep.zeroFirstRowFrom_g]; split_ifs with h1
    · exact ((hcol j i h1.1 h1.2).2).symm
    · dsimp only [R, of_apply]; exact ite_eq_right (by omega)
  rw [eval_eq_zeroFirstRowFrom_one_mul_elemUpp hn hm
      ((BDRep.hasUnitFirstRowBarFrom_def 1 R).mpr fun i j hi hj1 ↦ (hcol j i hi hj1).1)
      ((BDRep.hasZeroFirstRowSuperdiagFrom_def 2 R).mpr fun i j hi hj2 ↦
        ⟨(hcol j i hi (by omega)).1, by
          dsimp only [R, of_apply]; rw [ite_eq_right (by omega)]
          exact (hcol j i hi (by omega)).2⟩), hzf]
  dsimp only [R, of_apply]; rw [ite_eq_left ⟨rfl, rfl⟩]

private lemma posScale_flDiv_pert_swap {a b δ₁ δ₂ μ : ℝ} (hδ₁ : |δ₁| ≤ μ) (hδ₂ : |δ₂| ≤ μ)
    (hμ1 : μ < 1) : PosScale (flDiv a b δ₁) (flDiv a b δ₂) := by
  have h1 : 0 < 1 + δ₁ := by linarith [neg_le_abs δ₁]
  have h2 : 0 < 1 + δ₂ := by linarith [neg_le_abs δ₂]
  refine (posScale_def _ _).mpr ⟨(1 + δ₂) / (1 + δ₁), div_pos h2 h1, ?_⟩
  rw [flDiv_def, flDiv_def]; field_simp [h1.ne']

private lemma givensQRDataFL_y_eq_zero_of_ge {m p : ℕ} (hp : ¬ p + 1 < m) (x : ℕ → ℝ)
    (ρ : RoundEnv) : (givensQRDataFL m 1 x ρ).y p = 0 := by
  rw [givensQRDataFL_def]; dsimp only; exact ite_eq_right (by omega)

private lemma zeroFirstRowFrom_one_transpose_col {n m : ℕ} {B : BDRep n m ℝ}
    (hbar : B.HasUnitFirstRowBarFrom 1) :
    (B.zeroFirstRowFrom 1).transpose.HasZeroFirstColSubdiag :=
  (BDRep.hasZeroFirstColSubdiag_def _).mpr fun j i hi hj ↦
    (BDRep.hasZeroFirstRowSuperdiagFrom_def 1 _).mp
      (B.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom 1 hbar) i j hi hj

end Helpers

/-! ### 2. `rightOrthogElimRowAfterSecondBDFL` and Structural Invariants -/

section DefAndStructural

/-- Floating-point subtraction-free right orthogonal post-second-entry row elimination: zeroes
`(0, j)` for `2 ≤ j < m` while preserving column `0` and unit
normalization. -/
def rightOrthogElimRowAfterSecondBDFL {n m : ℕ} (B : BDRep n m ℝ) (ρ : RoundEnv) :
    BDRep n m ℝ :=
  if hnm : 0 < n ∧ 2 ≤ m then
    let x : ℕ → ℝ := fun q ↦ if hq : q + 1 < m then B.g ⟨0, hnm.1⟩ ⟨q + 1, hq⟩ else 0
    let out := givensQRDataFL m 1 x (ρ.sub 0)
    let u : ℕ → ℝ := fun p ↦ flDiv 1 (out.yBar p) ((ρ.sub 1).pert p)
    let v : ℕ → ℝ := fun p ↦ flDiv (out.y p) (out.yBar p) ((ρ.sub 2).pert p)
    let B_mid := (foldLeftElemUppProdAscFL m u v (m - 1)
      (B.zeroFirstRowFrom 1).transpose (ρ.sub 3)).transpose
    { gBar := B_mid.gBar, g := of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then
        flMul (B.g i j) (flDiv 1 (out.yBar 1) ((ρ.sub 4).pert 0)) ((ρ.sub 5).pert 0)
      else B_mid.g i j }
  else B

/-- Definitional expansion of `rightOrthogElimRowAfterSecondBDFL`. -/
theorem rightOrthogElimRowAfterSecondBDFL_def {n m : ℕ} (B : BDRep n m ℝ) (ρ : RoundEnv) :
    rightOrthogElimRowAfterSecondBDFL B ρ =
      if hnm : 0 < n ∧ 2 ≤ m then
        let x : ℕ → ℝ := fun q ↦ if hq : q + 1 < m then B.g ⟨0, hnm.1⟩ ⟨q + 1, hq⟩ else 0
        let out := givensQRDataFL m 1 x (ρ.sub 0)
        let u : ℕ → ℝ := fun p ↦ flDiv 1 (out.yBar p) ((ρ.sub 1).pert p)
        let v : ℕ → ℝ := fun p ↦ flDiv (out.y p) (out.yBar p) ((ρ.sub 2).pert p)
        let B_mid := (foldLeftElemUppProdAscFL m u v (m - 1)
          (B.zeroFirstRowFrom 1).transpose (ρ.sub 3)).transpose
        { gBar := B_mid.gBar, g := of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then
            flMul (B.g i j) (flDiv 1 (out.yBar 1) ((ρ.sub 4).pert 0)) ((ρ.sub 5).pert 0)
          else B_mid.g i j }
      else B := by rfl

/-- Unit-normalization preservation of `rightOrthogElimRowAfterSecondBDFL`. -/
theorem rightOrthogElimRowAfterSecondBDFL_isUnitNormalized {n m : ℕ} {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (rightOrthogElimRowAfterSecondBDFL B ρ).IsUnitNormalized := by
  dsimp [rightOrthogElimRowAfterSecondBDFL]; split_ifs
  · exact BDRep.isUnitNormalized_transpose_iff.mpr (foldLeftElemUppProdAscFL_unit m _ _ (m - 1)
      (ρ.sub 3) (BDRep.isUnitNormalized_transpose_iff.mpr
        (B.zeroFirstRowFrom_isUnitNormalized 1 hB)))
  · exact hB

/-- `rightOrthogElimRowAfterSecondBDFL B ρ` leaves column `0` completely unchanged. -/
theorem rightOrthogElimRowAfterSecondBDFL_firstCol_eq {n m : ℕ} (B : BDRep n m ℝ)
    (ρ : RoundEnv) (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) :
    (rightOrthogElimRowAfterSecondBDFL B ρ).gBar i j = B.gBar i j ∧
      (rightOrthogElimRowAfterSecondBDFL B ρ).g i j = B.g i j := by
  dsimp [rightOrthogElimRowAfterSecondBDFL]; split_ifs with hnm
  · obtain ⟨h1, h2⟩ := foldLeftElemUppProdAscFL_row_lt m _ _ (m - 1)
      (B.zeroFirstRowFrom 1).transpose (ρ.sub 3) j (by omega) i
    simp only [BDRep.transpose_gBar, BDRep.transpose_g, transpose_apply,
      BDRep.zeroFirstRowFrom_gBar, BDRep.zeroFirstRowFrom_g] at h1 h2
    dsimp only [of_apply]; rw [ite_eq_right (by omega)]
    exact ⟨h1, h2.trans (ite_eq_right (by omega))⟩
  · exact ⟨rfl, rfl⟩

/-- Preservation of `HasZeroFirstColSubdiag` by `rightOrthogElimRowAfterSecondBDFL`. -/
theorem rightOrthogElimRowAfterSecondBDFL_hasZeroFirstColSubdiag {n m : ℕ} {B : BDRep n m ℝ}
    (hcol : B.HasZeroFirstColSubdiag) (ρ : RoundEnv) :
    (rightOrthogElimRowAfterSecondBDFL B ρ).HasZeroFirstColSubdiag := by
  rw [BDRep.hasZeroFirstColSubdiag_def] at hcol ⊢; intro i j hj hi
  obtain ⟨h1, h2⟩ := rightOrthogElimRowAfterSecondBDFL_firstCol_eq B ρ i j hj
  exact ⟨h1.trans (hcol i j hj hi).1, h2.trans (hcol i j hj hi).2⟩

/-- Preservation of column `0` entries of `g` by `rightOrthogElimRowAfterSecondBDFL`. -/
theorem rightOrthogElimRowAfterSecondBDFL_g_zero_zero {n m : ℕ} (B : BDRep n m ℝ)
    (ρ : RoundEnv) (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) :
    (rightOrthogElimRowAfterSecondBDFL B ρ).g i j = B.g i j :=
  (rightOrthogElimRowAfterSecondBDFL_firstCol_eq B ρ i j hj).2

/-- Post-second-entry superdiagonal elimination `HasZeroFirstRowSuperdiagFrom 2` and unit bar
preservation `HasUnitFirstRowBarFrom 1` for `rightOrthogElimRowAfterSecondBDFL B ρ`. -/
theorem rightOrthogElimRowAfterSecondBDFL_firstRow_superdiag {n m : ℕ} {B : BDRep n m ℝ}
    (hbar : B.HasUnitFirstRowBarFrom 1) (ρ : RoundEnv) :
    (rightOrthogElimRowAfterSecondBDFL B ρ).HasZeroFirstRowSuperdiagFrom 2 ∧
      (rightOrthogElimRowAfterSecondBDFL B ρ).HasUnitFirstRowBarFrom 1 := by
  rw [BDRep.hasZeroFirstRowSuperdiagFrom_def, BDRep.hasUnitFirstRowBarFrom_def]
  dsimp [rightOrthogElimRowAfterSecondBDFL]; split_ifs with hnm
  · let out := givensQRDataFL m 1
      (fun q ↦ if hq : q + 1 < m then B.g ⟨0, hnm.1⟩ ⟨q + 1, hq⟩ else 0) (ρ.sub 0)
    have hmid := (BDRep.hasZeroFirstColSubdiag_def _).mp
      (foldLeftElemUppProdAscFL_firstCol m (fun p ↦ flDiv 1 (out.yBar p) ((ρ.sub 1).pert p))
        (fun p ↦ flDiv (out.y p) (out.yBar p) ((ρ.sub 2).pert p)) (m - 1) (ρ.sub 3)
        (zeroFirstRowFrom_one_transpose_col hbar))
    dsimp only [BDRep.transpose_gBar, BDRep.transpose_g, transpose_apply, of_apply]
    refine ⟨fun i j hi hj2 ↦ ⟨(hmid j i hi (by omega)).1, ?_⟩,
      fun i j hi hj1 ↦ (hmid j i hi hj1).1⟩
    rw [ite_eq_right (by omega)]; exact (hmid j i hi (by omega)).2
  · refine ⟨fun i j _ _ ↦ ?_, (BDRep.hasUnitFirstRowBarFrom_def 1 B).mp hbar⟩
    exfalso; have := i.2; have := j.2; omega

end DefAndStructural

/-! ### 3. Full Backward-Stability Specification of `rightOrthogElimRowAfterSecondBDFL` -/

section RightOrthogElimSpecFL

/-- Full floating-point backward-stability specification of `rightOrthogElimRowAfterSecondBDFL`. -/
theorem rightOrthogElimRowAfterSecondBDFL_spec {n m : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    {B₀ B : BDRep n m ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsB : B₀.PosScaled B) (hbar : B.HasUnitFirstRowBarFrom 1) :
    let res₀ := rightOrthogElimRowAfterSecondBDFL B₀ RoundEnv.zero
    let res := rightOrthogElimRowAfterSecondBDFL B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
      (∃ V₀ ∈ Matrix.orthogonalGroup (Fin m) ℝ,
        (∀ i j : Fin m, ((i : ℕ) = 0 ∨ (j : ℕ) = 0) →
          V₀ i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j) ∧
        res₀.eval = B₀.eval * V₀) ∧
      res₀.PosScaled res ∧ res.IsNonneg ∧ res.IsUnitNormalized ∧
      ∃ V_back ∈ Matrix.orthogonalGroup (Fin m) ℝ,
        (∀ i j : Fin m, ((i : ℕ) = 0 ∨ (j : ℕ) = 0) →
          V_back i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j) ∧
        ∃ M_back : Matrix (Fin n) (Fin m) ℝ,
          M_back.IsTotallyNonnegRect ∧ (M_back * V_back).IsTotallyNonnegRect ∧
          HasRelMinorPerturb (stepRelBound (6 * m) μ) M_back B.eval ∧
          HasRelMinorPerturb (stepRelBound (74 * m * (n + 1)) μ) (M_back * V_back) res.eval := by
  have hB : B.IsNonneg := hpsB.isNonneg hB₀
  have hB_u : B.IsUnitNormalized := hpsB.sameSign.isUnitNormalized hB₀_u
  have hbar₀ : B₀.HasUnitFirstRowBarFrom 1 := (hpsB.hasUnitFirstRowBarFrom_iff 1).mp hbar
  dsimp only [rightOrthogElimRowAfterSecondBDFL]; split_ifs with hnm
  · obtain ⟨hn, hm⟩ := hnm
    simp only [RoundEnv.sub_zero, RoundEnv.zero_pert]
    let x₀ : ℕ → ℝ := fun q ↦ if hq : q + 1 < m then B₀.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0
    let x : ℕ → ℝ := fun q ↦ if hq : q + 1 < m then B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0
    have hx₀ : ∀ p, 0 ≤ x₀ p := fun p ↦ by dsimp [x₀]; split_ifs; exacts [hB₀.2 _ _, le_rfl]
    have hx : ∀ p, 0 ≤ x p := fun p ↦ by dsimp [x]; split_ifs; exacts [hB.2 _ _, le_rfl]
    have hps_qr := givensQRDataFL_posScale (x := x) m 1 hx₀ (fun p ↦ by
      dsimp [x₀, x]; split_ifs; exacts [hpsB.g_posScale _ _, .refl 0]) hμ0 hμ1 (hρ.sub 0)
    have hzeq := givensQRDataFL_zero_eq m 1 x₀
    let out₀ := givensQRDataFL m 1 x₀ RoundEnv.zero
    let outHat := givensQRDataFL m 1 x (ρ.sub 0)
    let u₀ : ℕ → ℝ := fun p ↦ flDiv 1 (out₀.yBar p) 0
    let v₀ : ℕ → ℝ := fun p ↦ flDiv (out₀.y p) (out₀.yBar p) 0
    let uHat : ℕ → ℝ := fun p ↦ flDiv 1 (outHat.yBar p) ((ρ.sub 1).pert p)
    let vHat : ℕ → ℝ := fun p ↦ flDiv (outHat.y p) (outHat.yBar p) ((ρ.sub 2).pert p)
    have hy₀_pos1 : 0 < out₀.yBar 1 := (hps_qr 1 le_rfl (by omega)).1
    have hyHat_pos1 : 0 < outHat.yBar 1 := (hps_qr 1 le_rfl (by omega)).2.1
    obtain ⟨hm0_nn_tr, hm0_u_tr, hm0_ev_tr, hm_ps_tr, _, _⟩ :=
      foldLeftElemUppProdAscFL_pos_spec hμ0 hμ1 m (u₀ := u₀) (v₀ := v₀) (u := uHat) (v := vHat)
        (m - 1) (Nat.sub_le m 1) (ρ.sub 3) (hρ.sub 3)
        (fun p hp1 hpm ↦ by
          have hp := hps_qr p (by omega) hpm
          have hu0 : 0 < u₀ p := by dsimp [u₀]; rw [flDiv_zero_pert]; exact one_div_pos.mpr hp.1
          have huH : 0 < uHat p := flDiv_pos zero_lt_one hp.2.1 ((hρ.sub 1).apply p) hμ1
          have hu_ps : PosScale (u₀ p) (uHat p) := (posScale_def _ _).mpr
            ⟨uHat p / u₀ p, div_pos huH hu0, (div_mul_cancel₀ _ hu0.ne').symm⟩
          rcases lt_or_ge (p + 1) m with hlt | _
          · have hv0 : 0 ≤ v₀ p := by
              dsimp [v₀]; rw [flDiv_zero_pert]; have h2 := hp.2.2.2.1
              rwa [ite_eq_left hlt] at h2
            refine ⟨hu0.le, hv0, hu_ps, ?_⟩
            have h2 := hp.2.2.2.2.2; rw [ite_eq_left hlt, ite_eq_left hlt] at h2
            dsimp [v₀, vHat]; rw [flDiv_zero_pert]
            exact h2.trans (posScale_flDiv_pert_swap (((hρ.sub 0).sub p).apply 7)
              ((hρ.sub 2).apply p) hμ1)
          · have hv0_eq : v₀ p = 0 := by
              dsimp [v₀]; rw [givensQRDataFL_y_eq_zero_of_ge (by omega), flDiv_def, zero_div,
                zero_mul]
            have hvH_eq : vHat p = 0 := by
              dsimp [vHat]; rw [givensQRDataFL_y_eq_zero_of_ge (by omega), flDiv_def, zero_div,
                zero_mul]
            refine ⟨hu0.le, hv0_eq.symm.le, hu_ps, hv0_eq ▸ hvH_eq ▸ .refl 0⟩)
        (BDRep.isNonneg_transpose_iff.mpr (B₀.zeroFirstRowFrom_isNonneg 1 hB₀))
        (BDRep.isUnitNormalized_transpose_iff.mpr (B₀.zeroFirstRowFrom_isUnitNormalized 1 hB₀_u))
        (hpsB.zeroFirstRowFrom 1).transpose
    let B_mid₀ := (foldLeftElemUppProdAscFL m u₀ v₀ (m - 1)
      (B₀.zeroFirstRowFrom 1).transpose RoundEnv.zero).transpose
    let B_mid := (foldLeftElemUppProdAscFL m uHat vHat (m - 1)
      (B.zeroFirstRowFrom 1).transpose (ρ.sub 3)).transpose
    let res₀ : BDRep n m ℝ := ⟨B_mid₀.gBar, of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then flMul (B₀.g i j) (flDiv 1 (out₀.yBar 1) 0) 0
      else B_mid₀.g i j⟩
    let res : BDRep n m ℝ := ⟨B_mid.gBar, of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then
        flMul (B.g i j) (flDiv 1 (outHat.yBar 1) ((ρ.sub 4).pert 0)) ((ρ.sub 5).pert 0)
      else B_mid.g i j⟩
    have hm0_nn : B_mid₀.IsNonneg := BDRep.isNonneg_transpose_iff.mpr hm0_nn_tr
    have hm0_u : B_mid₀.IsUnitNormalized := BDRep.isUnitNormalized_transpose_iff.mpr hm0_u_tr
    have hm_ps : B_mid₀.PosScaled B_mid := hm_ps_tr.transpose
    have h0_nn : res₀.IsNonneg := ⟨hm0_nn.1, fun i j ↦ by
      dsimp only [res₀, of_apply]; split_ifs
      · rw [flMul_zero_pert, flDiv_zero_pert]
        exact mul_nonneg (hB₀.2 i j) (div_nonneg zero_le_one hy₀_pos1.le)
      · exact hm0_nn.2 i j⟩
    have h_ps : res₀.PosScaled res := (BDRep.posScaled_def _ _).mpr ⟨hm_ps.gBar_eq, fun i j ↦ by
      dsimp only [res₀, res, of_apply]; split_ifs
      · rw [flMul_zero_pert]
        have hd0 : 0 < flDiv 1 (out₀.yBar 1) 0 := by rw [flDiv_zero_pert]; positivity
        have hdH := flDiv_pos zero_lt_one hyHat_pos1 ((hρ.sub 4).apply 0) hμ1
        exact (hpsB.g_posScale i j).flMul ((posScale_def _ _).mpr
          ⟨_, div_pos hdH hd0, (div_mul_cancel₀ _ hd0.ne').symm⟩) ((hρ.sub 5).apply 0) hμ1
      · exact hm_ps.g_posScale i j⟩
    have h_nn : res.IsNonneg := h_ps.isNonneg h0_nn
    have h_u : res.IsUnitNormalized := h_ps.sameSign.isUnitNormalized hm0_u
    have h0_eval : ∃ V₀ ∈ Matrix.orthogonalGroup (Fin m) ℝ,
        (∀ i j : Fin m, ((i : ℕ) = 0 ∨ (j : ℕ) = 0) →
          V₀ i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j) ∧ res₀.eval = B₀.eval * V₀ := by
      refine ⟨givensQROrthogonal m 1 (fun _ ↦ 1) x₀,
        givensQROrthogonal_mem_orthogonalGroup m 1 _ _, fun i j hij ↦
          givensQROrthogonal_apply_of_lt m 1 _ _ i j
            (hij.imp (fun h ↦ by omega) (fun h ↦ by omega)), ?_⟩
      let out_ex₀ := givensQRData m 1 (fun _ ↦ 1) x₀
      have hmid0_ev : B_mid₀.eval = (B₀.zeroFirstRowFrom 1).eval * rangeProdDesc 1 m
          (fun p ↦ elemLow m p (1 / out_ex₀.yBar p) (out_ex₀.y p / out_ex₀.yBar p)) := by
        rw [show m - (m - 1) = 1 by omega] at hm0_ev_tr; dsimp only [B_mid₀]
        rw [BDRep.transpose_eval, hm0_ev_tr, Matrix.transpose_mul, BDRep.transpose_eval,
          Matrix.transpose_transpose, transpose_rangeProdAsc]; simp only [transpose_elemUpp]
        refine congrArg _ (rangeProdDesc_congr fun p hp1 hpm ↦ ?_)
        change elemLow m p (flDiv 1 (out₀.yBar p) 0) (flDiv (out₀.y p) (out₀.yBar p) 0) = _
        rw [flDiv_zero_pert, flDiv_zero_pert, hzeq.2.1 p hp1 hpm]
        rcases lt_or_ge (p + 1) m with hp_lt | _
        · rw [hzeq.2.2.1 p hp1 hp_lt]
        · rw [show p = m - 1 by omega, hzeq.2.2.2.1]
      have hres0_ev : res₀.eval = B_mid₀.eval *
          elemUpp m 0 1 (B₀.g ⟨0, hn⟩ ⟨1, by omega⟩ * (1 / out_ex₀.yBar 1)) := by
        rw [eval_update01_mid hn hm B_mid₀ (fun i j ↦ flMul (B₀.g i j) (flDiv 1 (out₀.yBar 1) 0) 0)
            ((BDRep.hasZeroFirstColSubdiag_def _).mp (foldLeftElemUppProdAscFL_firstCol m u₀ v₀
              (m - 1) RoundEnv.zero (zeroFirstRowFrom_one_transpose_col hbar₀))),
          flMul_zero_pert, flDiv_zero_pert, hzeq.2.1 1 le_rfl (by omega)]
      have hbar2₀ : B₀.HasUnitFirstRowBarFrom 2 := (BDRep.hasUnitFirstRowBarFrom_def 2 B₀).mpr
        fun i j hi hj2 ↦ (BDRep.hasUnitFirstRowBarFrom_def 1 B₀).mp hbar₀ i j hi (by omega)
      have hV0_eq : elimFirstRowFactorFrom 2 B₀ * rangeProdDesc 1 m (fun p ↦ elemLow m p
          (1 / out_ex₀.yBar p) (out_ex₀.y p / out_ex₀.yBar p)) =
          givensQROrthogonal m 1 (fun _ ↦ 1) x₀ := by
        have helim_tr : (elimFirstRowFactorFrom 2 B₀)ᵀ =
            bilow m 1 m (fun _ ↦ 1) (fun q ↦ -x₀ q) := by
          ext i j; rw [elimFirstRowFactorFrom_def, dite_eq_left hn, transpose_apply, biupp_apply,
            bilow_apply]; have := i.2; have := j.2; dsimp only [x₀]
          split_ifs <;> first | rfl | (exfalso; omega)
        rw [← transpose_inj, Matrix.transpose_mul, transpose_rangeProdDesc]
        simp only [transpose_elemLow, helim_tr]; rw [← givensQRInvProd_def]
        exact (transpose_givensQROrthogonal_eq fun p hp1 hpm ↦ ((givensQRData_yBar_pos (n := m)
          (k := 1) (x := x₀) (fun _ _ _ ↦ zero_lt_one)).2 p hp1 hpm).ne').symm
      rw [hres0_ev, hmid0_ev, Matrix.mul_assoc, ← elemUpp_zero_mul_rangeProdDesc_elemLow hm,
        ← Matrix.mul_assoc, ← zeroFirstRowFrom_two_eval hn hm hbar₀,
        B₀.zeroFirstRowFrom_eval (by omega : 1 ≤ 2) hbar2₀, Matrix.mul_assoc, hV0_eq]
    refine ⟨h0_nn, hm0_u, h0_eval, h_ps, h_nn, h_u, ?_⟩
    obtain ⟨xBar_back, x_back, ⟨hxBar_rel, hx_rel, hxBar_pos, hx_back_nn⟩,
        hy_pos, hyBar_rel, hy_rel, _⟩ :=
      givensQRDataFL_backward_spec m 1 x (ρ.sub 0) hμ0 hμ1 (hρ.sub 0)
    set outBack := givensQRData m 1 xBar_back x_back
    set V_back := givensQROrthogonal m 1 xBar_back x_back
    set M_back := (B.zeroFirstRowFrom 1).eval * elemUpp m 0 1 (B.g ⟨0, hn⟩ ⟨1, by omega⟩) *
      rangeProdAsc 1 m (fun q ↦ elemUpp m q (1 / xBar_back q) (x_back q / xBar_back q))
    have hpref_cn := ((B.zeroFirstRowFrom 1).isTotallyNonnegRect
      (B.zeroFirstRowFrom_isNonneg 1 hB)).mul
      (isTotallyNonnegRect_elemUpp m 0 zero_le_one (hB.2 ⟨0, hn⟩ ⟨1, by omega⟩))
    have hsuf_cn := isTotallyNonnegRect_rangeProdAsc fun q (_ : 1 ≤ q) (_ : q < m) ↦
      isTotallyNonnegRect_elemUpp m q (div_nonneg zero_le_one (hxBar_pos q).le)
        (div_nonneg (hx_back_nn q (hx q)) (hxBar_pos q).le)
    have hM_pert : HasRelMinorPerturb (stepRelBound (6 * m) μ) M_back B.eval := by
      have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hpref_cn hsuf_cn (refl_step μ _)
        (hasRelMinorPerturb_rangeProdAsc_elemUpp_back (n := m) (k := 1) hμ0 hμ1
          (fun q _ _ ↦ hx q) (fun q _ _ ↦ hxBar_pos q) (fun q _ _ ↦ hxBar_rel q)
          (fun q _ _ ↦ hx_rel q))
      have hbar2 : B.HasUnitFirstRowBarFrom 2 := (BDRep.hasUnitFirstRowBarFrom_def 2 B).mpr
        fun i j hi hj2 ↦ (BDRep.hasUnitFirstRowBarFrom_def 1 B).mp hbar i j hi (by omega)
      have helim_inv : rangeProdAsc 1 m (fun q ↦ elemUpp m q 1 (x q)) =
          elimFirstRowInvFactorFrom 2 B := by
        have hstep := rangeProdAsc_succ_right (a := 1) (b := m - 1) (by omega)
          (fun q ↦ elemUpp m q 1 (x q))
        rw [Nat.sub_add_cancel (by omega)] at hstep
        have hxm : x (m - 1) = 0 := by dsimp [x]; exact dite_eq_right (by omega)
        rw [elimFirstRowInvFactorFrom_def, dite_eq_left hn, show 2 - 1 = 1 by omega,
          hstep, hxm, elemUpp_one_zero, Matrix.mul_one]
      have hB_ev : (B.zeroFirstRowFrom 1).eval * elemUpp m 0 1 (B.g ⟨0, hn⟩ ⟨1, by omega⟩) *
          rangeProdAsc 1 m (fun q ↦ elemUpp m q 1 (x q)) = B.eval := by
        rw [← zeroFirstRowFrom_two_eval hn hm hbar, helim_inv,
          B.zeroFirstRowFrom_eval (by omega : 1 ≤ 2) hbar2, Matrix.mul_assoc,
          elimFirstRowFactorFrom_mul_inv, Matrix.mul_one]
      rw [Nat.zero_add, hB_ev] at hmul
      exact hmul.mono (stepRelBound_mono_left (Nat.mul_le_mul_left 6 (Nat.sub_le m 1)) hμ0 hμ1)
    have hMV_eq : M_back * V_back = (B.zeroFirstRowFrom 1).eval * rangeProdDesc 1 m
        (fun p ↦ elemLow m p (1 / outBack.yBar p) (outBack.y p / outBack.yBar p)) *
        elemUpp m 0 1 (B.g ⟨0, hn⟩ ⟨1, by omega⟩ * (1 / outBack.yBar 1)) := by
      have hprod_eq : rangeProdAsc 1 m (fun q ↦ elemUpp m q (1 / xBar_back q)
            (x_back q / xBar_back q)) * V_back = rangeProdDesc 1 m (fun p ↦
              elemLow m p (1 / outBack.yBar p) (outBack.y p / outBack.yBar p)) := by
        rw [← transpose_inj, Matrix.transpose_mul, transpose_rangeProdAsc, transpose_rangeProdDesc]
        simp only [transpose_elemUpp, transpose_elemLow]
        rw [transpose_givensQROrthogonal_eq (fun p hp1 hpm ↦ (hy_pos p hp1 hpm).1.ne'),
          Matrix.mul_assoc, bilow_mul_rangeProdDesc_elemLow_inv (fun p _ _ ↦ (hxBar_pos p).ne'),
          Matrix.mul_one, givensQRInvProd_def]
      dsimp only [M_back]; rw [Matrix.mul_assoc ((B.zeroFirstRowFrom 1).eval * _), hprod_eq,
        Matrix.mul_assoc, elemUpp_zero_mul_rangeProdDesc_elemLow hm, ← Matrix.mul_assoc]
    have hy_nn := givensQRData_nonneg (n := m) (k := 1) (fun q _ _ ↦ (hxBar_pos q).le)
      (fun q _ _ ↦ hx_back_nn q (hx q))
    have hM_mid_cn : ((B.zeroFirstRowFrom 1).eval * rangeProdDesc 1 m
        (fun p ↦ elemLow m p (1 / outBack.yBar p)
          (outBack.y p / outBack.yBar p))).IsTotallyNonnegRect :=
      ((B.zeroFirstRowFrom 1).isTotallyNonnegRect (B.zeroFirstRowFrom_isNonneg 1 hB)).mul
        (isTotallyNonnegRect_rangeProdDesc fun p hp1 hpm ↦ by
          have hyB_pos := (hy_pos p hp1 hpm).1
          refine isTotallyNonnegRect_elemLow m p (div_nonneg zero_le_one hyB_pos.le) ?_
          rcases lt_or_ge (p + 1) m with hp1' | _
          · exact div_nonneg (hy_nn.2.2.1 p hp1 hp1') hyB_pos.le
          · rw [show p = m - 1 by omega, givensQRData_y_last, zero_div])
    have he01_cn := isTotallyNonnegRect_elemUpp m 0 zero_le_one (mul_nonneg
      (hB.2 ⟨0, hn⟩ ⟨1, by omega⟩) (div_nonneg zero_le_one (hy_pos 1 le_rfl (by omega)).1.le))
    have hMV_cn : (M_back * V_back).IsTotallyNonnegRect := by
      rw [hMV_eq]; exact hM_mid_cn.mul he01_cn
    have hfold_rel := foldLeftElemUppProdAscFL_rel_spec (ku := 4) (kv := 8) hμ0 hμ1 m (m - 1)
      (Nat.sub_le m 1) (ρ.sub 3) (hρ.sub 3) (u₀ := fun p ↦ 1 / outBack.yBar p)
      (v₀ := fun p ↦ outBack.y p / outBack.yBar p) (u := uHat) (v := vHat) (fun p hp1 hpm ↦ by
        have hp1' : 1 ≤ p := by omega
        have hyB_pos := (hy_pos p hp1' hpm).1
        refine ⟨div_nonneg zero_le_one hyB_pos.le, ?_, ?_, ?_⟩
        · rcases lt_or_ge (p + 1) m with hlt | _
          · exact div_nonneg (hy_nn.2.2.1 p hp1' hlt) hyB_pos.le
          · rw [show p = m - 1 by omega, givensQRData_y_last, zero_div]
        · dsimp [uHat]; rw [flDiv_def, one_div, one_div]; exact relApprox_trans hμ1
            (relApprox_inv hμ1 (hyBar_rel p hp1' hpm))
            (relApprox_one_round hμ0 hμ1 ((hρ.sub 1).apply p))
        · dsimp [vHat]; rcases lt_or_ge (p + 1) m with hlt | _
          · rw [flDiv_def]; exact relApprox_trans hμ1 (relApprox_div hμ1 (hy_rel p hp1' hlt)
              (hyBar_rel p hp1' hpm)) (relApprox_one_round hμ0 hμ1 ((hρ.sub 2).apply p))
          · rw [givensQRDataFL_y_eq_zero_of_ge (by omega : ¬ p + 1 < m), show p = m - 1 by omega,
              givensQRData_y_last, flDiv_def, zero_div, zero_div, zero_mul]
            exact relApprox_mono (Nat.zero_le 8) hμ0 hμ1 (relApprox_refl μ 0))
      (BDRep.isNonneg_transpose_iff.mpr (B.zeroFirstRowFrom_isNonneg 1 hB))
      (BDRep.isUnitNormalized_transpose_iff.mpr (B.zeroFirstRowFrom_isUnitNormalized 1 hB_u))
    have hfold_rel' : HasRelMinorPerturb (stepRelBound ((m - 1) * (4 + 8 + 60 * (n + 1))) μ)
        ((B.zeroFirstRowFrom 1).eval * rangeProdDesc 1 m
          (fun p ↦ elemLow m p (1 / outBack.yBar p) (outBack.y p / outBack.yBar p)))
        B_mid.eval := by
      rw [show m - (m - 1) = 1 by omega] at hfold_rel
      rw [← hasRelMinorPerturb_transpose_iff, Matrix.transpose_mul, transpose_rangeProdDesc,
        ← BDRep.transpose_eval]
      simpa only [B_mid, BDRep.transpose_eval, Matrix.transpose_transpose, transpose_elemLow] using
        hfold_rel
    have hres_ev := eval_update01_mid hn hm B_mid
      (fun i j ↦ flMul (B.g i j) (flDiv 1 (outHat.yBar 1) ((ρ.sub 4).pert 0)) ((ρ.sub 5).pert 0))
      ((BDRep.hasZeroFirstColSubdiag_def _).mp (foldLeftElemUppProdAscFL_firstCol m uHat vHat
        (m - 1) (ρ.sub 3) (zeroFirstRowFrom_one_transpose_col hbar)))
    have helem01_rel : HasRelMinorPerturb (stepRelBound 5 μ)
        (elemUpp m 0 1 (B.g ⟨0, hn⟩ ⟨1, by omega⟩ * (1 / outBack.yBar 1)))
        (elemUpp m 0 1 (flMul (B.g ⟨0, hn⟩ ⟨1, by omega⟩)
          (flDiv 1 (outHat.yBar 1) ((ρ.sub 4).pert 0)) ((ρ.sub 5).pert 0))) := by
      have hdiv : RelApprox 4 μ (1 / outBack.yBar 1)
          (flDiv 1 (outHat.yBar 1) ((ρ.sub 4).pert 0)) := by
        rw [flDiv_def, one_div, one_div]; exact relApprox_trans hμ1
          (relApprox_inv hμ1 (hyBar_rel 1 le_rfl (by omega)))
          (relApprox_one_round hμ0 hμ1 ((hρ.sub 4).apply 0))
      have h1 : RelApprox 4 μ (B.g ⟨0, hn⟩ ⟨1, by omega⟩ * (1 / outBack.yBar 1))
          (B.g ⟨0, hn⟩ ⟨1, by omega⟩ * flDiv 1 (outHat.yBar 1) ((ρ.sub 4).pert 0)) := by
        simpa only [zero_add] using relApprox_mul hμ1 (relApprox_refl μ _) hdiv
      exact hasRelMinorPerturb_elemUpp_rel m 0 hμ0 hμ1
        (relApprox_mono (Nat.zero_le 5) hμ0 hμ1 (relApprox_refl μ 1)) <| by
          rw [flMul_def]
          exact relApprox_trans hμ1 h1 (relApprox_one_round hμ0 hμ1 ((hρ.sub 5).apply 0))
    have hMV_pert := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hM_mid_cn he01_cn
      hfold_rel' helem01_rel
    rw [← hMV_eq, ← hres_ev] at hMV_pert
    refine ⟨V_back, givensQROrthogonal_mem_orthogonalGroup m 1 xBar_back x_back,
      fun i j hij ↦ givensQROrthogonal_apply_of_lt m 1 _ _ i j
        (hij.imp (fun h ↦ by omega) (fun h ↦ by omega)),
      M_back, hpref_cn.mul hsuf_cn, hMV_cn, hM_pert,
      hMV_pert.mono (stepRelBound_mono_left (by
        rw [show 74 * m * (n + 1) = (m - 1) * (74 * (n + 1)) + 74 * (n + 1) by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]; ring]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)) hμ0 hμ1)⟩
  · refine ⟨hB₀, hB₀_u, ⟨1, OneMemClass.one_mem _, fun _ _ _ ↦ rfl, (Matrix.mul_one _).symm⟩,
      hpsB, hB, hB_u, 1, OneMemClass.one_mem _, fun _ _ _ ↦ rfl, B.eval,
      B.isTotallyNonnegRect hB, by rw [Matrix.mul_one]; exact B.isTotallyNonnegRect hB,
      hasRelMinorPerturb_of_eq hμ0 hμ1 rfl,
      by rw [Matrix.mul_one]; exact hasRelMinorPerturb_of_eq hμ0 hμ1 rfl⟩

end RightOrthogElimSpecFL

/-! ### 4. Stage Singular-Value and Rank Theorems for `rightOrthogElimRowAfterSecondBDFL` -/

section RightOrthogElimStageSV

/-- Stage singular-value and rank theorem for `rightOrthogElimRowAfterSecondBDFL` (two-factor with
left factor `L_trail`). -/
theorem rightOrthogElimRowAfterSecondBDFL_twoFactor_stage_sv {n₀ n_K t n' r' m' : ℕ} {μ : ℝ}
    {ρ : RoundEnv} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (h2Nμ : 2 * ((80 * m' * (r' + 1) : ℕ) : ℝ) * μ < 1)
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    {B₁₀ B₁ : BDRep r' m' ℝ} (hB₁₀ : B₁₀.IsNonneg) (hB₁₀_u : B₁₀.IsUnitNormalized)
    (hps₁ : B₁₀.PosScaled B₁) (hbar : B₁.HasUnitFirstRowBarFrom 1)
    {L_trail : Matrix (Fin n') (Fin r') ℝ} (hL_cn : L_trail.IsTotallyNonnegRect) :
    let B₁_out := rightOrthogElimRowAfterSecondBDFL B₁ ρ
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (L_trail * B₁.eval)
    let M_out := deflateStageMatrix n₀ n_K t n' m' htn htm d e (L_trail * B₁_out.eval)
    M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K),
      SVRelApprox (80 * m' * (r' + 1)) μ
        ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  intro B₁_out M_in M_out
  obtain ⟨_, _, _, _, _, _, V_back, hV, hV0, M_back, hM_cn, hMV_cn, hM_B, hMV_out⟩ :=
    rightOrthogElimRowAfterSecondBDFL_spec hμ0 hμ1 hρ hB₁₀ hB₁₀_u hps₁ hbar
  have h1_pert := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hL_cn hM_cn (refl_step μ L_trail) hM_B
  rw [Nat.zero_add] at h1_pert
  have h2N1 : 2 * ((6 * m' : ℕ) : ℝ) * μ < 1 := by
    have hle : 6 * m' ≤ 80 * m' * (r' + 1) := (Nat.le_mul_of_pos_right _
      (Nat.succ_pos r')).trans (Nat.mul_le_mul_right _ (by omega : 6 * m' ≤ 80 * m'))
    nlinarith [(Nat.cast_le (α := ℝ)).mpr hle]
  obtain ⟨hrank1, hsv1⟩ := sv_rank_of_minor_pert hμ0 hμ1 h2N1 htn htm hd he
    (hL_cn.mul hM_cn) h1_pert
  have hV0' : ∀ hm' : 0 < m',
      (∀ a : Fin m', V_back a ⟨0, hm'⟩ = if (a : ℕ) = 0 then 1 else 0) ∧
      (∀ b : Fin m', V_back ⟨0, hm'⟩ b = if (b : ℕ) = 0 then 1 else 0) := fun hm' ↦
    ⟨fun a ↦ by simpa [Matrix.one_apply, Fin.ext_iff] using hV0 a ⟨0, hm'⟩ (Or.inr rfl),
     fun b ↦ by simpa [Matrix.one_apply, Fin.ext_iff, eq_comm] using hV0 ⟨0, hm'⟩ b (Or.inl rfl)⟩
  have h_orth := deflateStageMatrix_orthog_right_sv_rank htn htm d e (L_trail * M_back) hV hV0'
  rw [Matrix.mul_assoc] at h_orth
  have h2_pert := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 hL_cn hMV_cn
    (refl_step μ L_trail) hMV_out
  rw [Nat.zero_add] at h2_pert
  have h2N2 : 2 * ((74 * m' * (r' + 1) : ℕ) : ℝ) * μ < 1 := by
    nlinarith [(Nat.cast_le (α := ℝ)).mpr
      (Nat.mul_le_mul_right (r' + 1) (by omega : 74 * m' ≤ 80 * m'))]
  obtain ⟨hrank2, hsv2⟩ := sv_rank_of_minor_pert hμ0 hμ1 h2N2 htn htm hd he
    (hL_cn.mul hMV_cn) h2_pert
  refine ⟨hrank2.trans (h_orth.1.trans hrank1.symm), fun i ↦ ?_⟩
  have hs1 := (hsv1 i).symm h2N1; rw [← h_orth.2] at hs1
  have hsum : 6 * m' + 74 * m' * (r' + 1) ≤ 80 * m' * (r' + 1) := by
    have h1 : 6 * m' ≤ 6 * m' * (r' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r')
    rw [show 80 * m' * (r' + 1) = 6 * m' * (r' + 1) + 74 * m' * (r' + 1) by ring]; omega
  have h2Nsum : 2 * ((6 * m' + 74 * m' * (r' + 1) : ℕ) : ℝ) * μ < 1 := by
    nlinarith [(Nat.cast_le (α := ℝ)).mpr hsum]
  exact (hs1.trans hμ0 h2Nsum (hsv2 i)).mono hsum hμ0 h2Nμ

/-- Single-factor stage singular-value and rank specialization of
`rightOrthogElimRowAfterSecondBDFL_twoFactor_stage_sv`. -/
theorem rightOrthogElimRowAfterSecondBDFL_stage_sv {n₀ n_K t n' m' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (h2Nμ : 2 * ((80 * m' * (n' + 1) : ℕ) : ℝ) * μ < 1)
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    {B₀ B : BDRep n' m' ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsB : B₀.PosScaled B) (hbar : B.HasUnitFirstRowBarFrom 1) :
    let B_out := rightOrthogElimRowAfterSecondBDFL B ρ
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval
    let M_out := deflateStageMatrix n₀ n_K t n' m' htn htm d e B_out.eval
    M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K),
      SVRelApprox (80 * m' * (n' + 1)) μ
        ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  simpa only [Matrix.one_mul] using rightOrthogElimRowAfterSecondBDFL_twoFactor_stage_sv
    hμ0 hμ1 hρ h2Nμ htn htm hd he hB₀ hB₀_u hpsB hbar (isTotallyNonnegRect_one n')

end RightOrthogElimStageSV

end
end Papers.arxiv_2510_10502
