module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Holroyd, Radu Cimpeanu, Susana N.
   Gomes, "Non-linear estimators for the observation and stabilisation of falling liquid films",
   arXiv:2506.16987 (v1), https://arxiv.org/abs/2506.16987v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2506_16987.FinslerAndLQR

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Kleinman's Newton–Lyapunov CARE Iteration, LQR Optimality, and Moore–Penrose Estimation

This module formalizes Kleinman's Newton–Lyapunov existence and uniqueness theorem for the
continuous algebraic Riccati equation (CARE), infinite-horizon LQR cost optimality, and
Moore–Penrose pseudoinverse static estimation (`z = C⁺ y`) for Oscar Holroyd, Radu Cimpeanu,
and Susana N. Gomes, *Non-linear estimators for the observation and stabilisation of falling
liquid films* (`arXiv:2506.16987v1`), in Lean with standard Lean axioms.

## Main declarations

- `existsUnique_stabilizing_care_of_isStabilizable`: Kleinman's Newton–Lyapunov iteration
  proving existence and uniqueness of the stabilizing positive-definite CARE solution when
  `Q.PosDef`, `R.PosDef`, and `(A, B)` is stabilizable.
- `hasDerivAt_quadForm_of_satisfiesCARE`, `discreteQuadraticCost_closedLoop_eq`,
  `le_discreteQuadraticCost_of_satisfiesCARE`: completion-of-squares differential identity and
  infinite-horizon LQR cost optimality `J(x, u) ≥ x₀ᵀ P x₀`.
- `moorePenroseMatrix`, `penrose_identities_moorePenroseMatrix`,
  `norm_toEuclideanLin_moorePenroseMatrix_sub_le`, `norm_moorePenroseMatrix_le_of_eq_residual`,
  `exists_ne_zero_mulVec_eq_zero_of_card_lt`: Moore–Penrose pseudoinverse static state estimator
  `z = C⁺ y` (Section 4.1, line 324), minimum-norm least-squares optimality, and strict kernel
  information loss when `Fintype.card p < Fintype.card n`.

## Source correspondence (`article-arxiv.tex`, Sections 4–4.1, lines 304–325)

- `sec:restricted_observations` (line 308): `existsUnique_stabilizing_care_of_isStabilizable`,
  `discreteQuadraticCost_closedLoop_eq`, `le_discreteQuadraticCost_of_satisfiesCARE`.
- `sub:observation_and_estimation` (line 324): `moorePenroseMatrix`,
  `penrose_identities_moorePenroseMatrix`, `norm_toEuclideanLin_moorePenroseMatrix_sub_le`,
  `exists_ne_zero_mulVec_eq_zero_of_card_lt`.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2506_16987

/-! ### 1. Kleinman's Newton–Lyapunov Iteration and Infinite-Horizon LQR Optimality -/

section KleinmanAndLQROptimality

variable {n m : Type*}

private lemma posSemidef_quad_two_nonneg {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (i j : n) :
    0 ≤ S i i + 2 * S i j + S j j := by
  have hsymm : S j i = S i j := by simpa using (hS.1.apply j i).symm
  have hv := hS.2 (.single i 1 + .single j 1)
  have hin : ∀ (a : n) (xa : ℝ),
      (Finsupp.single i (1 : ℝ) + Finsupp.single j 1).sum (fun b xb ↦ star xa * S a b * xb) =
        xa * (S a i + S a j) := fun a xa ↦ by
    simp_rw [star_trivial, mul_assoc, ← Finsupp.mul_sum]
    rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]; simp
  have hsum : (Finsupp.single i (1 : ℝ) + Finsupp.single j 1).sum
      (fun a xa ↦ (Finsupp.single i (1 : ℝ) + Finsupp.single j 1).sum
        (fun b xb ↦ star xa * S a b * xb)) = (S i i + S i j) + (S j i + S j j) := by
    simp_rw [hin]; rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    simp
  rw [hsum, hsymm] at hv
  linarith

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_tendsto_of_posSemidef_antitone [Finite n] {P : ℕ → Matrix n n ℝ}
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) (hpsd : ∀ k, (P k).PosSemidef) :
    ∃ P_inf : Matrix n n ℝ, Tendsto P atTop (𝓝 P_inf) ∧ P_inf.PosSemidef := by
  classical
  let : Fintype n := Fintype.ofFinite n
  have hdiag : ∀ i : n, ∃ l : ℝ, Tendsto (fun k ↦ P k i i) atTop (𝓝 l) := fun i ↦
    ⟨_, tendsto_atTop_ciInf
      (antitone_nat_of_succ_le fun k ↦ sub_nonneg.mp (hanti k).diag_nonneg)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact (hpsd k).diag_nonneg⟩⟩
  have hquad : ∀ i j : n, ∃ q : ℝ,
      Tendsto (fun k ↦ P k i i + 2 * P k i j + P k j j) atTop (𝓝 q) := fun i j ↦
    ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ by
        have hq := posSemidef_quad_two_nonneg (hanti k) i j; simp only [Matrix.sub_apply] at hq
        linarith)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact posSemidef_quad_two_nonneg (hpsd k) i j⟩⟩
  choose d hd using hdiag
  choose q hq using hquad
  let P_inf : Matrix n n ℝ := Matrix.of fun i j ↦ (q i j - d i - d j) / 2
  have hlim : Tendsto P atTop (𝓝 P_inf) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      ((((hq i j).sub (hd i)).sub (hd j)).div_const 2).congr fun k ↦ by ring
  have hsymm : P_inf.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    have htr_cont : Continuous fun M : Matrix n n ℝ ↦ Mᵀ := continuous_id.matrix_transpose
    have htr : Tendsto (fun k ↦ (P k)ᵀ) atTop (𝓝 P_infᵀ) := (htr_cont.tendsto P_inf).comp hlim
    have heq : (fun k ↦ (P k)ᵀ) = P := funext fun k ↦ (hpsd k).isHermitian.isSymm.eq
    exact tendsto_nhds_unique (heq ▸ htr) hlim
  refine ⟨P_inf, hlim, ⟨hsymm, fun v ↦ ?_⟩⟩
  have hfin : Tendsto (fun k ↦ v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * P k i j * xj)
      atTop (𝓝 (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * P_inf i j * xj)) := by
    refine tendsto_finset_sum_real _ _ _ fun i _ ↦ tendsto_finset_sum_real _ _ _ fun j _ ↦ ?_
    exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i)) j)).mul
      tendsto_const_nhds
  exact ge_of_tendsto' hfin fun k ↦ (hpsd k).2 v

private lemma lyapunov_feedback_care_identity [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ}
    {Y : Matrix n n ℝ} (K : Matrix m n ℝ) (hR : R.PosDef) (hY : Y.IsSymm) :
    (A + B * K)ᵀ * Y + Y * (A + B * K) + Q + Kᵀ * R * K =
      (Aᵀ * Y + Y * A + Q - Y * B * R⁻¹ * Bᵀ * Y) +
        (K - lqrGain B R Y)ᵀ * R * (K - lqrGain B R Y) := by
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRinv_symm : R⁻¹.IsSymm := hR.isHermitian.isSymm.inv
  set G : Matrix m n ℝ := lqrGain B R Y
  have hGt : Gᵀ = -(Y * B * R⁻¹) := by
    dsimp only [G]
    rw [lqrGain_def, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hY.eq, hRinv_symm.eq, Matrix.mul_assoc]
  have hRG : R * G = -(Bᵀ * Y) := by
    dsimp only [G]
    rw [lqrGain_def, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRRinv,
      Matrix.one_mul]
  have hGtR : Gᵀ * R = -(Y * B) := by
    rw [hGt, Matrix.neg_mul, Matrix.mul_assoc, hRinvR, Matrix.mul_one]
  have hGtRG : Gᵀ * R * G = Y * B * R⁻¹ * Bᵀ * Y := by
    calc Gᵀ * R * G
        = -(Y * B) * -(R⁻¹ * Bᵀ * Y) := by rw [hGtR]; dsimp only [G]; rw [lqrGain_def]
      _ = Y * B * R⁻¹ * Bᵀ * Y := by
          rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          simp only [Matrix.mul_assoc]
  have hexp : (K - G)ᵀ * R * (K - G) = Kᵀ * R * K + Kᵀ * (Bᵀ * Y) + (Y * B) * K +
      Y * B * R⁻¹ * Bᵀ * Y := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      hGtRG, Matrix.mul_assoc Kᵀ R G, hRG, hGtR, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add]
    abel
  rw [hexp, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc Kᵀ Bᵀ Y, ← Matrix.mul_assoc Y B K]
  abel

/-- **Kleinman's Theorem (existence and uniqueness of the stabilizing positive-definite CARE
solution).** If `Q.PosDef`, `R.PosDef`, and `(A, B)` is stabilizable, then there exists a unique
symmetric positive-definite matrix `P : Matrix n n ℝ` satisfying `SatisfiesCARE A B Q R P` and
`IsHurwitz (A + B * lqrGain B R P)`. -/
theorem existsUnique_stabilizing_care_of_isStabilizable [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsStabilizable A B) :
    ∃! P : Matrix n n ℝ,
      P.PosDef ∧ SatisfiesCARE A B Q R P ∧ IsHurwitz (A + B * lqrGain B R P) := by
  obtain ⟨K₀, hK₀⟩ := isStabilizable_iff.mp hstab
  have hstep : ∀ {K : Matrix m n ℝ} {P : Matrix n n ℝ},
      IsHurwitz (A + B * K) → P.PosDef →
      (A + B * K)ᵀ * P + P * (A + B * K) + (Q + Kᵀ * R * K) = 0 →
      let K' := lqrGain B R P
      IsHurwitz (A + B * K') ∧ (lyapunovIntegral (A + B * K') (Q + K'ᵀ * R * K')).PosDef ∧
        (P - lyapunovIntegral (A + B * K') (Q + K'ᵀ * R * K')).PosSemidef ∧
        (A + B * K')ᵀ * lyapunovIntegral (A + B * K') (Q + K'ᵀ * R * K') +
          lyapunovIntegral (A + B * K') (Q + K'ᵀ * R * K') * (A + B * K') +
          (Q + K'ᵀ * R * K') = 0 := by
    intro K P _ hP_pd hP_lyap K'
    have hPsymm : P.IsSymm := hP_pd.isHermitian.isSymm
    have hid_K := lyapunov_feedback_care_identity A B Q K hR hPsymm
    have h0 : (A + B * K)ᵀ * P + P * (A + B * K) + Q + Kᵀ * R * K = 0 := by
      simpa only [add_assoc] using hP_lyap
    rw [h0] at hid_K
    have hres_eq : -(Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P) =
        (K - K')ᵀ * R * (K - K') := add_eq_zero_iff_neg_eq.mp hid_K.symm
    have hres_psd : (-(Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P)).PosSemidef := by
      rw [hres_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hR.posSemidef.conjTranspose_mul_mul_same (K - K')
    have hid_K' := lyapunov_feedback_care_identity A B Q K' hR hPsymm
    rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] at hid_K'
    have hK'_lyap_pd : (-((A + B * K')ᵀ * P + P * (A + B * K'))).PosDef := by
      have heq : -((A + B * K')ᵀ * P + P * (A + B * K')) =
          Q + (K'ᵀ * R * K' + -(Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P)) := by
        have h1 : (A + B * K')ᵀ * P + P * (A + B * K') =
            (Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P) - (Q + K'ᵀ * R * K') :=
          eq_sub_of_add_eq (by simpa only [add_assoc] using hid_K')
        rw [h1]; abel
      rw [heq]
      have hKRK_psd : (K'ᵀ * R * K').PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hR.posSemidef.conjTranspose_mul_mul_same K'
      exact hQ.add_posSemidef (hKRK_psd.add hres_psd)
    have hK'_hurw : IsHurwitz (A + B * K') := isHurwitz_of_lyapunov hP_pd hK'_lyap_pd
    let P' := lyapunovIntegral (A + B * K') (Q + K'ᵀ * R * K')
    have hMK'_pd : (Q + K'ᵀ * R * K').PosDef := by
      refine hQ.add_posSemidef ?_
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hR.posSemidef.conjTranspose_mul_mul_same K'
    have hP'_pd : P'.PosDef := hK'_hurw.posDef_lyapunovIntegral hMK'_pd
    have hP'_lyap : (A + B * K')ᵀ * P' + P' * (A + B * K') + (Q + K'ᵀ * R * K') = 0 :=
      hK'_hurw.lyapunovIntegral_eq (Q + K'ᵀ * R * K')
    have hdiff_eq : P - P' =
        lyapunovIntegral (A + B * K') (-(Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P)) := by
      let W := -(Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P)
      refine sub_eq_zero.mp (eq_zero_of_sylvester_eq_zero hK'_hurw hK'_hurw ?_)
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have h1 : (A + B * K')ᵀ * P + P * (A + B * K') =
          (Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P) - (Q + K'ᵀ * R * K') :=
        eq_sub_of_add_eq (by simpa only [add_assoc] using hid_K')
      have h2 : (A + B * K')ᵀ * P' + P' * (A + B * K') = -(Q + K'ᵀ * R * K') :=
        eq_neg_of_add_eq_zero_left hP'_lyap
      have hlyap_diff : (A + B * K')ᵀ * (P - P') + (P - P') * (A + B * K') + W = 0 := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        have h3 : ((A + B * K')ᵀ * P - (A + B * K')ᵀ * P') +
              (P * (A + B * K') - P' * (A + B * K')) + W =
            ((A + B * K')ᵀ * P + P * (A + B * K')) -
              ((A + B * K')ᵀ * P' + P' * (A + B * K')) + W := by abel
        rw [h3, h1, h2]; dsimp only [W]; abel
      have hlyap_int := hK'_hurw.lyapunovIntegral_eq W
      have hdiff : ((A + B * K')ᵀ * (P - P') - (A + B * K')ᵀ * lyapunovIntegral (A + B * K') W) +
            ((P - P') * (A + B * K') - lyapunovIntegral (A + B * K') W * (A + B * K')) =
          ((A + B * K')ᵀ * (P - P') + (P - P') * (A + B * K') + W) -
            ((A + B * K')ᵀ * lyapunovIntegral (A + B * K') W +
              lyapunovIntegral (A + B * K') W * (A + B * K') + W) := by abel
      rw [hdiff, hlyap_diff, hlyap_int, sub_self]
    have hdiff_psd : (P - P').PosSemidef := by
      rw [hdiff_eq]
      exact hK'_hurw.posSemidef_lyapunovIntegral hres_psd
    exact ⟨hK'_hurw, hP'_pd, hdiff_psd, hP'_lyap⟩
  have hM₀_pd : (Q + K₀ᵀ * R * K₀).PosDef := by
    refine hQ.add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.posSemidef.conjTranspose_mul_mul_same K₀
  let P₀ := lyapunovIntegral (A + B * K₀) (Q + K₀ᵀ * R * K₀)
  have hP₀_pd : P₀.PosDef := hK₀.posDef_lyapunovIntegral hM₀_pd
  have hP₀_lyap : (A + B * K₀)ᵀ * P₀ + P₀ * (A + B * K₀) + (Q + K₀ᵀ * R * K₀) = 0 :=
    hK₀.lyapunovIntegral_eq (Q + K₀ᵀ * R * K₀)
  let State := { KP : Matrix m n ℝ × Matrix n n ℝ //
    IsHurwitz (A + B * KP.1) ∧ KP.2.PosDef ∧
      (A + B * KP.1)ᵀ * KP.2 + KP.2 * (A + B * KP.1) + (Q + KP.1ᵀ * R * KP.1) = 0 }
  let s₀ : State := ⟨(K₀, P₀), hK₀, hP₀_pd, hP₀_lyap⟩
  let next : State → State := fun s ↦
    let h := hstep s.2.1 s.2.2.1 s.2.2.2
    ⟨(lqrGain B R s.1.2, lyapunovIntegral (A + B * lqrGain B R s.1.2)
        (Q + (lqrGain B R s.1.2)ᵀ * R * lqrGain B R s.1.2)),
      h.1, h.2.1, h.2.2.2⟩
  let seq : ℕ → State := fun k ↦ Nat.rec s₀ (fun _ s ↦ next s) k
  let Kseq : ℕ → Matrix m n ℝ := fun k ↦ (seq k).1.1
  let Pseq : ℕ → Matrix n n ℝ := fun k ↦ (seq k).1.2
  have hK_succ : ∀ k, Kseq (k + 1) = lqrGain B R (Pseq k) := fun _ ↦ rfl
  have hP_anti : ∀ k, (Pseq k - Pseq (k + 1)).PosSemidef := fun k ↦
    (hstep (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2).2.2.1
  have hP_psd : ∀ k, (Pseq k).PosSemidef := fun k ↦ (seq k).2.2.1.posSemidef
  have hP_lyap : ∀ k, (A + B * Kseq k)ᵀ * Pseq k + Pseq k * (A + B * Kseq k) +
      (Q + (Kseq k)ᵀ * R * Kseq k) = 0 := fun k ↦ (seq k).2.2.2
  obtain ⟨Pstar, hP_lim, hPstar_psd⟩ := exists_tendsto_of_posSemidef_antitone hP_anti hP_psd
  have hK_lim : Tendsto (fun k ↦ Kseq (k + 1)) atTop (𝓝 (lqrGain B R Pstar)) := by
    have hcont : Continuous fun X : Matrix n n ℝ ↦ -(R⁻¹ * Bᵀ * X) :=
      (continuous_const.matrix_mul continuous_id).neg
    simpa only [Function.comp_def, hK_succ, lqrGain_def] using (hcont.tendsto Pstar).comp hP_lim
  have hP_lim_succ : Tendsto (fun k ↦ Pseq (k + 1)) atTop (𝓝 Pstar) :=
    hP_lim.comp (tendsto_add_atTop_nat 1)
  let Kstar := lqrGain B R Pstar
  have hlyap_lim :
      (A + B * Kstar)ᵀ * Pstar + Pstar * (A + B * Kstar) + (Q + Kstarᵀ * R * Kstar) = 0 := by
    have hcont : Continuous fun p : Matrix m n ℝ × Matrix n n ℝ ↦
        (A + B * p.1)ᵀ * p.2 + p.2 * (A + B * p.1) + (Q + p.1ᵀ * R * p.1) := by fun_prop
    have hlim := (hcont.tendsto (Kstar, Pstar)).comp (hK_lim.prodMk_nhds hP_lim_succ)
    have hconst : (fun k ↦ (A + B * Kseq (k + 1))ᵀ * Pseq (k + 1) +
        Pseq (k + 1) * (A + B * Kseq (k + 1)) +
        (Q + (Kseq (k + 1))ᵀ * R * Kseq (k + 1))) = fun _ ↦ 0 :=
      funext fun k ↦ hP_lyap (k + 1)
    exact tendsto_nhds_unique (hlim.congr fun k ↦ congrFun hconst k) tendsto_const_nhds
  have hcare : SatisfiesCARE A B Q R Pstar := by
    rw [satisfiesCARE_iff]
    have hid := lyapunov_feedback_care_identity A B Q Kstar hR hPstar_psd.isHermitian.isSymm
    dsimp only [Kstar] at hid hlyap_lim
    rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] at hid
    rw [← hid]
    simpa only [add_assoc] using hlyap_lim
  have hcl_lyap_pd : (-((A + B * Kstar)ᵀ * Pstar + Pstar * (A + B * Kstar))).PosDef := by
    have heq' : -((A + B * Kstar)ᵀ * Pstar + Pstar * (A + B * Kstar)) = Q + Kstarᵀ * R * Kstar := by
      rw [eq_neg_of_add_eq_zero_left hlyap_lim, neg_neg]
    rw [heq']
    refine hQ.add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.posSemidef.conjTranspose_mul_mul_same Kstar
  have hPstar_pd : Pstar.PosDef := by
    refine hPstar_psd.posDef_iff_mulVec_injective.mpr fun x y hxy ↦ ?_
    rw [← sub_eq_zero]
    set v := x - y
    have hPv : Pstar.mulVec v = 0 := by simp [v, Matrix.mulVec_sub, hxy]
    have hv0 : dotProduct v ((-((A + B * Kstar)ᵀ * Pstar + Pstar * (A + B * Kstar))).mulVec v) =
        0 := by
      rw [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add,
        ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero, dotProduct_zero,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hPstar_psd.isHermitian.isSymm.eq, hPv, zero_dotProduct, add_zero, neg_zero]
    by_contra hv_ne
    have hpos : 0 < dotProduct v
        ((-((A + B * Kstar)ᵀ * Pstar + Pstar * (A + B * Kstar))).mulVec v) := by
      simpa only [star_trivial] using hcl_lyap_pd.dotProduct_mulVec_pos hv_ne
    linarith
  have hcl_hurw : IsHurwitz (A + B * Kstar) := isHurwitz_of_lyapunov hPstar_pd hcl_lyap_pd
  refine ⟨Pstar, ⟨hPstar_pd, hcare, hcl_hurw⟩, fun P₁ ⟨hP₁_pd, hP₁_care, hP₁_hurw⟩ ↦ ?_⟩
  set A₁ := A + B * lqrGain B R P₁
  set A₂ := A + B * Kstar
  have hsylv : A₁ᵀ * (P₁ - Pstar) + (P₁ - Pstar) * A₂ = 0 := by
    set W : Matrix n n ℝ := B * R⁻¹ * Bᵀ
    have hW_symm : W.IsSymm := by
      dsimp only [W]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hR.isHermitian.isSymm.inv.eq, Matrix.mul_assoc]
    have hr₁ : Aᵀ * P₁ + P₁ * A + Q - P₁ * W * P₁ = 0 := by
      simpa only [satisfiesCARE_iff, W, Matrix.mul_assoc] using hP₁_care
    have hr₂ : Aᵀ * Pstar + Pstar * A + Q - Pstar * W * Pstar = 0 := by
      simpa only [satisfiesCARE_iff, W, Matrix.mul_assoc] using hcare
    have hA₁t : A₁ᵀ = Aᵀ - P₁ * W := by
      dsimp only [A₁]
      rw [lqrGain_def, Matrix.mul_neg, ← sub_eq_add_neg, Matrix.transpose_sub,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP₁_pd.isHermitian.isSymm.eq,
        hR.isHermitian.isSymm.inv.eq]
      simp only [W, Matrix.mul_assoc]
    have hA₂ : A₂ = A - W * Pstar := by
      dsimp only [A₂, Kstar]
      rw [lqrGain_def, Matrix.mul_neg, ← sub_eq_add_neg]
      simp only [W, Matrix.mul_assoc]
    rw [hA₁t, hA₂]
    calc (Aᵀ - P₁ * W) * (P₁ - Pstar) + (P₁ - Pstar) * (A - W * Pstar)
        = (Aᵀ * P₁ + P₁ * A + Q - P₁ * W * P₁) -
            (Aᵀ * Pstar + Pstar * A + Q - Pstar * W * Pstar) := by noncomm_ring
      _ = 0 := by rw [hr₁, hr₂, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_sylvester_eq_zero hP₁_hurw hcl_hurw hsylv)

/-- Along any trajectory `HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t`, if `P.IsSymm` solves
`SatisfiesCARE A B Q R P` and `R.PosDef`, the quadratic value `x t ⬝ᵥ P *ᵥ x t` differentiates to
`-(x t ⬝ᵥ Q *ᵥ x t + u t ⬝ᵥ R *ᵥ u t) + (u t - K *ᵥ x t) ⬝ᵥ R *ᵥ (u t - K *ᵥ x t)` where
`K = lqrGain B R P`. -/
theorem hasDerivAt_quadForm_of_satisfiesCARE [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hP : P.IsSymm) (hR : R.PosDef) (hcare : SatisfiesCARE A B Q R P)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A.mulVec (x t) + B.mulVec (u t)) t) :
    HasDerivAt (fun s ↦ dotProduct (x s) (P.mulVec (x s)))
      (-(dotProduct (x t) (Q.mulVec (x t)) + dotProduct (u t) (R.mulVec (u t))) +
        dotProduct (u t - (lqrGain B R P).mulVec (x t))
          (R.mulVec (u t - (lqrGain B R P).mulVec (x t)))) t := by
  have hPx : HasDerivAt (fun s ↦ P.mulVec (x s)) (P.mulVec (A.mulVec (x t) + B.mulVec (u t))) t :=
    (LinearMap.toContinuousLinearMap P.mulVecLin).hasFDerivAt.comp_hasDerivAt t hx
  have hd : HasDerivAt (fun s ↦ dotProduct (x s) (P.mulVec (x s)))
      (dotProduct (A.mulVec (x t) + B.mulVec (u t)) (P.mulVec (x t)) +
        dotProduct (x t) (P.mulVec (A.mulVec (x t) + B.mulVec (u t)))) t := by
    simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hPx i)
  refine hd.congr_deriv ?_
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  set xt := x t
  set ut := u t
  set K := lqrGain B R P
  have hRKx : R.mulVec (K.mulVec xt) = -(Bᵀ.mulVec (P.mulVec xt)) := by
    dsimp only [K]
    rw [lqrGain_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRRinv, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  have hKRK : dotProduct (K.mulVec xt) (R.mulVec (K.mulVec xt)) =
      dotProduct xt ((P * B * R⁻¹ * Bᵀ * P).mulVec xt) := by
    rw [hRKx, dotProduct_neg]
    dsimp only [K]
    rw [lqrGain_def, Matrix.neg_mulVec, neg_dotProduct, neg_neg, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, dotProduct_comm]
  have hcross1 : dotProduct ut (R.mulVec (K.mulVec xt)) =
      -dotProduct (B.mulVec ut) (P.mulVec xt) := by
    rw [hRKx, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hcross2 : dotProduct (K.mulVec xt) (R.mulVec ut) =
      -dotProduct (B.mulVec ut) (P.mulVec xt) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRsymm.eq, dotProduct_comm, hcross1]
  have hAtP : dotProduct (A.mulVec xt) (P.mulVec xt) = dotProduct xt ((Aᵀ * P).mulVec xt) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  have hPA : dotProduct xt (P.mulVec (A.mulVec xt)) = dotProduct xt ((P * A).mulVec xt) := by
    rw [Matrix.mulVec_mulVec]
  have hBP : dotProduct xt (P.mulVec (B.mulVec ut)) = dotProduct (B.mulVec ut) (P.mulVec xt) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  have hcare_xt : dotProduct xt ((Aᵀ * P).mulVec xt) + dotProduct xt ((P * A).mulVec xt) =
      dotProduct xt ((P * B * R⁻¹ * Bᵀ * P).mulVec xt) - dotProduct xt (Q.mulVec xt) := by
    have h0 : (Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P).mulVec xt = 0 := by
      rw [satisfiesCARE_iff.mp hcare, Matrix.zero_mulVec]
    have hdot : dotProduct xt ((Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P).mulVec xt) = 0 := by
      rw [h0, dotProduct_zero]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_add] at hdot
    linarith
  rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add, hAtP, hPA, hBP,
    Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross1, hcross2, hKRK]
  linarith

/-- **Optimal infinite-horizon LQR cost under closed-loop state feedback `u = lqrGain B R P *ᵥ x`.**
If `P.PosDef`, `R.PosDef`, `SatisfiesCARE A B Q R P`, and `A_c = A + B * lqrGain B R P` is Hurwitz,
then along the closed-loop trajectory `x t = exp (t • A_c) *ᵥ x₀` with feedback
`u t = lqrGain B R P *ᵥ x t`, the stage cost is integrable on `[0, ∞)` and
`discreteQuadraticCost Q R x u = x₀ ⬝ᵥ P *ᵥ x₀`. -/
theorem discreteQuadraticCost_closedLoop_eq [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.PosDef) (hR : R.PosDef) (hcare : SatisfiesCARE A B Q R P)
    (hhurw : IsHurwitz (A + B * lqrGain B R P)) (x₀ : n → ℝ) :
    let K := lqrGain B R P
    let A_c := A + B * K
    let x : ℝ → n → ℝ := fun t ↦ (NormedSpace.exp (t • A_c)).mulVec x₀
    let u : ℝ → m → ℝ := fun t ↦ K.mulVec (x t)
    IntegrableOn (fun t ↦ dotProduct (x t) (Q.mulVec (x t)) + dotProduct (u t) (R.mulVec (u t)))
      (Set.Ici (0 : ℝ)) ∧
      discreteQuadraticCost Q R x u = dotProduct x₀ (P.mulVec x₀) := by
  intro K A_c x u
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (A.mulVec (x t) + B.mulVec (u t)) t := fun t ↦ by
    open scoped Matrix.Norms.L2Operator in
    let ev : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
      { toFun := fun M ↦ M.mulVec x₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M x₀
        cont := continuous_id.matrix_mulVec continuous_const }
    open scoped Matrix.Norms.L2Operator in
    have hAexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A_c))
        (A_c * NormedSpace.exp (t • A_c)) t := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' A_c t
    open scoped Matrix.Norms.L2Operator in
    have hd := ev.hasFDerivAt.comp_hasDerivAt t hAexp
    refine hd.congr_deriv ?_
    change (A_c * NormedSpace.exp (t • A_c)).mulVec x₀ = A.mulVec (x t) + B.mulVec (u t)
    dsimp only [A_c, x, u]
    rw [Matrix.add_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  let V : ℝ → ℝ := fun t ↦ dotProduct (x t) (P.mulVec (x t))
  let cost : ℝ → ℝ := fun t ↦ dotProduct (x t) (Q.mulVec (x t)) + dotProduct (u t) (R.mulVec (u t))
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (-cost t) t := fun t ↦ by
    have hd := hasDerivAt_quadForm_of_satisfiesCARE hP.isHermitian.isSymm hR hcare (hx_deriv t)
    have hu_eq : u t - K.mulVec (x t) = 0 := sub_self _
    rw [hu_eq, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hd
    exact hd
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    have hexp_lim := hhurw.tendsto_exp_atTop_zero
    have hev_cont : Continuous fun M : Matrix n n ℝ ↦ M.mulVec x₀ :=
      continuous_id.matrix_mulVec continuous_const
    have hlim := (hev_cont.tendsto 0).comp hexp_lim
    simpa only [Function.comp_def, Matrix.zero_mulVec] using hlim
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hV_cont : Continuous fun v : n → ℝ ↦ dotProduct v (P.mulVec v) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hlim := (hV_cont.tendsto 0).comp hx_lim
    simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using hlim
  have hneg_V_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s ↦ -V s) (cost t) t := fun t _ ↦
    (hV_deriv t).neg.congr_deriv (neg_neg (cost t))
  have hcost_int : IntegrableOn cost (Set.Ici (0 : ℝ)) := by
    open scoped Matrix.Norms.L2Operator in
    have hf_int := hhurw.integrableOn_exp_conj (Q + Kᵀ * R * K)
    open scoped Matrix.Norms.L2Operator in
    let qCLM : Matrix n n ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ dotProduct x₀ (M.mulVec x₀)
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
        cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
    have hcomp_int : IntegrableOn (fun t ↦ qCLM (NormedSpace.exp (t • A_cᵀ) *
        (Q + Kᵀ * R * K) * NormedSpace.exp (t • A_c))) (Set.Ici (0 : ℝ)) :=
      qCLM.integrable_comp hf_int
    refine hcomp_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ici
    change dotProduct x₀
        ((NormedSpace.exp (t • A_cᵀ) * (Q + Kᵀ * R * K) * NormedSpace.exp (t • A_c)).mulVec x₀) =
      cost t
    have hexp_tr : NormedSpace.exp (t • A_cᵀ) = (NormedSpace.exp (t • A_c))ᵀ := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    rw [hexp_tr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    change dotProduct (x t) ((Q + Kᵀ * R * K).mulVec (x t)) = cost t
    rw [Matrix.add_mulVec, dotProduct_add]
    conv_lhs =>
      rhs
      rw [Matrix.mul_assoc Kᵀ R K,
        ← Matrix.mulVec_mulVec (M := Kᵀ) (N := R * K) (v := x t), Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec (M := R) (N := K) (v := x t)]
  have hftc : ∫ t in Set.Ioi (0 : ℝ), cost t = 0 - (-V 0) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hneg_V_deriv
      (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hcost_int) (by simpa using hV_lim.neg)
  have hV0 : V 0 = dotProduct x₀ (P.mulVec x₀) := by
    simp [V, x]
  refine ⟨hcost_int, ?_⟩
  rw [discreteQuadraticCost_def, integral_Ici_eq_integral_Ioi, hftc, sub_neg_eq_add, zero_add, hV0]

/-- **Infinite-horizon LQR optimality.** Suppose `P.IsSymm`, `Q.PosSemidef`, `R.PosDef`, and
`SatisfiesCARE A B Q R P`. For every state-control pair `(x, u)` starting at `x 0 = x₀` that
satisfies `HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t` on `[0, ∞)`, `Tendsto x atTop (𝓝 0)`, and has
integrable stage cost on `[0, ∞)`, we have `x₀ ⬝ᵥ P *ᵥ x₀ ≤ discreteQuadraticCost Q R x u`, with
exact formula `discreteQuadraticCost Q R x u = x₀ ⬝ᵥ P *ᵥ x₀ + ∫ t in [0, ∞), (u t - K *ᵥ x t) ⬝ᵥ
R *ᵥ (u t - K *ᵥ x t)`. -/
theorem le_discreteQuadraticCost_of_satisfiesCARE [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hP : P.IsSymm) (_hQ : Q.PosSemidef) (hR : R.PosDef)
    (hcare : SatisfiesCARE A B Q R P) {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (A.mulVec (x t) + B.mulVec (u t)) t)
    (hx_lim : Tendsto x atTop (𝓝 0))
    (hcost_int : IntegrableOn
      (fun t ↦ dotProduct (x t) (Q.mulVec (x t)) + dotProduct (u t) (R.mulVec (u t)))
      (Set.Ici (0 : ℝ))) :
    dotProduct (x 0) (P.mulVec (x 0)) ≤ discreteQuadraticCost Q R x u ∧
      discreteQuadraticCost Q R x u =
        dotProduct (x 0) (P.mulVec (x 0)) +
          ∫ t in Set.Ici (0 : ℝ),
            dotProduct (u t - (lqrGain B R P).mulVec (x t))
              (R.mulVec (u t - (lqrGain B R P).mulVec (x t))) := by
  let K := lqrGain B R P
  let V : ℝ → ℝ := fun t ↦ dotProduct (x t) (P.mulVec (x t))
  let cost : ℝ → ℝ := fun t ↦ dotProduct (x t) (Q.mulVec (x t)) + dotProduct (u t) (R.mulVec (u t))
  let sq : ℝ → ℝ := fun t ↦ dotProduct (u t - K.mulVec (x t)) (R.mulVec (u t - K.mulVec (x t)))
  have hV_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt V (-cost t + sq t) t := fun t ht ↦
    hasDerivAt_quadForm_of_satisfiesCARE hP hR hcare (hx t ht)
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hV_cont : Continuous fun v : n → ℝ ↦ dotProduct v (P.mulVec v) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hlim := (hV_cont.tendsto 0).comp hx_lim
    simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using hlim
  have hsq_nn : ∀ t : ℝ, 0 ≤ sq t := fun t ↦ by
    simpa only [sq, star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
  have hcost_ioi : IntegrableOn cost (Set.Ioi (0 : ℝ)) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hcost_int
  have hV_cont_Ici : ContinuousOn V (Set.Ici 0) :=
    fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt
  have hsq_ioc : ∀ T : ℝ, 0 ≤ T → IntegrableOn sq (Set.Ioc 0 T) := fun T hT ↦ by
    by_cases h0T : 0 < T
    · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hcost_ioo : IntegrableOn cost (Set.Ioo 0 T) :=
        hcost_ioi.mono_set Ioo_subset_Ioi_self
      have hcost_icc : IntegrableOn cost (Set.Icc 0 T) :=
        hcost_int.mono_set Icc_subset_Ici_self
      have hmeas_deriv : AEMeasurable (fun t ↦ -cost t + sq t)
          (volume.restrict (Set.Ioo 0 T)) := by
        apply (aemeasurable_derivWithin_Ioi V _).congr
        refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
        exact (hV_deriv t (le_of_lt ht.1)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
      have hmeas_sq : AEStronglyMeasurable sq (volume.restrict (Set.Ioo 0 T)) := by
        have hsum := hmeas_deriv.aestronglyMeasurable.add hcost_ioo.aestronglyMeasurable
        exact hsum.congr (ae_of_all _ fun t ↦ by dsimp; ring)
      suffices H : (∫⁻ t in Set.Ioo 0 T, ‖sq t‖₊) ≤
          ENNReal.ofReal ((V T - V 0) + ∫ t in (0 : ℝ)..T, cost t) from
        ⟨hmeas_sq, H.trans_lt ENNReal.ofReal_lt_top⟩
      by_contra! H
      obtain ⟨f, fle, fint, hf⟩ := exists_lt_lintegral_simpleFunc_of_lt_lintegral H
      let F : ℝ → ℝ := fun t ↦ (f t : ℝ)
      have intF_ioo : IntegrableOn F (Set.Ioo 0 T) :=
        ⟨f.measurable.coe_nnreal_real.aestronglyMeasurable,
          by simpa only [F, hasFiniteIntegral_iff_eNorm, NNReal.eNorm_eq] using fint⟩
      have intF_icc : IntegrableOn F (Set.Icc 0 T) :=
        (integrableOn_Icc_iff_integrableOn_Ioo).mpr intF_ioo
      have hA : ∫⁻ t : ℝ in Set.Ioo 0 T, f t = ENNReal.ofReal (∫ t in Set.Ioo 0 T, F t) :=
        lintegral_coe_eq_integral _ intF_ioo
      rw [hA] at hf
      have hB : (∫ t : ℝ in Set.Ioo 0 T, F t) ≤ (V T - V 0) + ∫ t in (0 : ℝ)..T, cost t := by
        have hle := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hT
          (hV_cont_Ici.mono Icc_subset_Ici_self)
          (fun t ht ↦ (hV_deriv t (le_of_lt ht.1)).hasDerivWithinAt)
          (hcost_icc.neg.add intF_icc) (fun t ht ↦ by
            have hft : (f t : ℝ) ≤ ‖sq t‖ := NNReal.coe_le_coe.mpr (fle t)
            rw [Real.norm_of_nonneg (hsq_nn t)] at hft
            change -cost t + F t ≤ -cost t + sq t
            linarith)
        have hint_cost : IntervalIntegrable cost volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hcost_icc
        have hint_F : IntervalIntegrable F volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr intF_icc
        have hsum_eq : (∫ t in (0 : ℝ)..T, (-cost + F) t) =
            -(∫ t in (0 : ℝ)..T, cost t) + ∫ t in (0 : ℝ)..T, F t := by
          have hadd := intervalIntegral.integral_add hint_cost.neg hint_F
          have hneg : ∫ t in (0 : ℝ)..T, (-cost) t = -∫ t in (0 : ℝ)..T, cost t :=
            intervalIntegral.integral_neg
          exact hadd.trans (by rw [hneg])
        have hF_eq : ∫ t in Set.Ioo 0 T, F t = ∫ t in (0 : ℝ)..T, F t := by
          rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
        linarith
      exact lt_irrefl _ (hf.trans_le (ENNReal.ofReal_le_ofReal hB))
    · simp [Set.Ioc_eq_empty h0T]
  have hftc_T : ∀ T : ℝ, 0 < T →
      ∫ t in (0 : ℝ)..T, sq t = (V T - V 0) + ∫ t in (0 : ℝ)..T, cost t := fun T hT ↦ by
    have hcost_ii : IntervalIntegrable cost volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (hcost_ioi.mono_set Ioc_subset_Ioi_self)
    have hsq_ii : IntervalIntegrable sq volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hsq_ioc T hT.le)
    have hV_ii : IntervalIntegrable (fun t ↦ -cost t + sq t) volume 0 T :=
      hcost_ii.neg.add hsq_ii
    have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (hV_cont_Ici.mono Icc_subset_Ici_self) (fun t ht ↦ hV_deriv t ht.1.le) hV_ii
    have hsum_eq : (∫ t in (0 : ℝ)..T, (-cost t + sq t)) =
        -(∫ t in (0 : ℝ)..T, cost t) + ∫ t in (0 : ℝ)..T, sq t := by
      have hadd := intervalIntegral.integral_add hcost_ii.neg hsq_ii
      have hneg : ∫ t in (0 : ℝ)..T, (-cost) t = -∫ t in (0 : ℝ)..T, cost t :=
        intervalIntegral.integral_neg
      exact hadd.trans (by rw [hneg])
    linarith
  have hsq_ioi : IntegrableOn sq (Set.Ioi (0 : ℝ)) := by
    have hlim_rhs : Tendsto (fun T : ℝ ↦ (V T - V 0) + ∫ t in (0 : ℝ)..T, cost t) atTop
        (𝓝 ((0 - V 0) + ∫ t in Set.Ioi (0 : ℝ), cost t)) :=
      (hV_lim.sub_const (V 0)).add
        (intervalIntegral_tendsto_integral_Ioi 0 hcost_ioi tendsto_id)
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto
      ((0 - V 0) + ∫ t in Set.Ioi (0 : ℝ), cost t) 0
      (fun T ↦ by
        rcases le_or_gt 0 T with hT | hT
        · exact hsq_ioc T hT
        · simp [Set.Ioc_eq_empty (not_lt.mpr hT.le)])
      tendsto_id ?_
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [← hftc_T T hT]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_)
    exact (Real.norm_of_nonneg (hsq_nn t)).symm
  have hV_ioi : IntegrableOn (fun t ↦ -cost t + sq t) (Set.Ioi (0 : ℝ)) :=
    hcost_ioi.neg.add hsq_ioi
  have hftc_inf : ∫ t in Set.Ioi (0 : ℝ), (-cost t + sq t) = 0 - V 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hV_deriv hV_ioi hV_lim
  have hsum_inf : (∫ t in Set.Ioi (0 : ℝ), (-cost t + sq t)) =
      -(∫ t in Set.Ioi (0 : ℝ), cost t) + ∫ t in Set.Ioi (0 : ℝ), sq t := by
    have hadd := integral_add hcost_ioi.neg hsq_ioi
    have hneg : ∫ t in Set.Ioi (0 : ℝ), (-cost) t = -∫ t in Set.Ioi (0 : ℝ), cost t :=
      integral_neg cost
    exact hadd.trans (by rw [hneg])
  have heq_cost : discreteQuadraticCost Q R x u =
      V 0 + ∫ t in Set.Ici (0 : ℝ), sq t := by
    rw [discreteQuadraticCost_def, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    change (∫ t in Set.Ioi (0 : ℝ), cost t) = V 0 + ∫ t in Set.Ioi (0 : ℝ), sq t
    linarith
  have hsq_int_nn : 0 ≤ ∫ t in Set.Ici (0 : ℝ), sq t :=
    setIntegral_nonneg measurableSet_Ici fun t _ ↦ hsq_nn t
  exact ⟨by linarith, heq_cost⟩

end KleinmanAndLQROptimality

/-! ### 2. Moore–Penrose Pseudoinverse Static State Estimation -/

section MoorePenroseEstimation

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Matrix representation `C.toEuclideanLin.moorePenroseInverse` of the Moore–Penrose pseudoinverse
`C⁺ : Matrix n p ℝ` of an observation matrix `C : Matrix p n ℝ` with respect to the standard
Euclidean inner products on `ℝ^n` and `ℝ^p`. -/
def moorePenroseMatrix (C : Matrix p n ℝ) : Matrix n p ℝ :=
  Matrix.toEuclideanLin.symm C.toEuclideanLin.moorePenroseInverse

theorem moorePenroseMatrix_def (C : Matrix p n ℝ) :
    moorePenroseMatrix C = Matrix.toEuclideanLin.symm C.toEuclideanLin.moorePenroseInverse := by
  rfl

@[simp, grind =]
theorem toEuclideanLin_moorePenroseMatrix (C : Matrix p n ℝ) :
    (moorePenroseMatrix C).toEuclideanLin = C.toEuclideanLin.moorePenroseInverse := by
  rw [moorePenroseMatrix_def, LinearEquiv.apply_symm_apply]

/-- First Penrose identity: `C * moorePenroseMatrix C * C = C`. -/
@[simp, grind =]
theorem mul_moorePenroseMatrix_mul (C : Matrix p n ℝ) :
    C * moorePenroseMatrix C * C = C := by
  apply Matrix.toEuclideanLin.injective
  have h := C.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self
  rwa [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, toEuclideanLin_moorePenroseMatrix,
    LinearMap.comp_assoc]

/-- Second Penrose identity: `moorePenroseMatrix C * C * moorePenroseMatrix C =
moorePenroseMatrix C`. -/
@[simp, grind =]
theorem moorePenroseMatrix_mul_mul_self (C : Matrix p n ℝ) :
    moorePenroseMatrix C * C * moorePenroseMatrix C = moorePenroseMatrix C := by
  apply Matrix.toEuclideanLin.injective
  have h := C.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'
  rwa [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, toEuclideanLin_moorePenroseMatrix,
    LinearMap.comp_assoc]

/-- Third Penrose identity: `(C * moorePenroseMatrix C)ᵀ = C * moorePenroseMatrix C`. -/
theorem isSymm_mul_moorePenroseMatrix (C : Matrix p n ℝ) :
    (C * moorePenroseMatrix C).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    Matrix.toLpLin_mul_same, toEuclideanLin_moorePenroseMatrix]
  exact C.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp

/-- Fourth Penrose identity: `(moorePenroseMatrix C * C)ᵀ = moorePenroseMatrix C * C`. -/
theorem isSymm_moorePenroseMatrix_mul (C : Matrix p n ℝ) :
    (moorePenroseMatrix C * C).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    Matrix.toLpLin_mul_same, toEuclideanLin_moorePenroseMatrix]
  exact C.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'

/-- All four Penrose equations hold simultaneously for `moorePenroseMatrix C`. -/
theorem penrose_identities_moorePenroseMatrix (C : Matrix p n ℝ) :
    C * moorePenroseMatrix C * C = C ∧
      moorePenroseMatrix C * C * moorePenroseMatrix C = moorePenroseMatrix C ∧
      (C * moorePenroseMatrix C)ᵀ = C * moorePenroseMatrix C ∧
      (moorePenroseMatrix C * C)ᵀ = moorePenroseMatrix C * C :=
  ⟨mul_moorePenroseMatrix_mul C, moorePenroseMatrix_mul_mul_self C,
    (isSymm_mul_moorePenroseMatrix C).eq, (isSymm_moorePenroseMatrix_mul C).eq⟩

/-- **Least-squares residual minimization of `moorePenroseMatrix C`.** For every observation
`y : EuclideanSpace ℝ p` and candidate state `z : EuclideanSpace ℝ n`,
`‖C.toEuclideanLin ((moorePenroseMatrix C).toEuclideanLin y) - y‖ ≤ ‖C.toEuclideanLin z - y‖`,
with equality iff `C.toEuclideanLin z = C.toEuclideanLin ((moorePenroseMatrix C).toEuclideanLin y)`.
-/
theorem norm_toEuclideanLin_moorePenroseMatrix_sub_le (C : Matrix p n ℝ)
    (y : EuclideanSpace ℝ p) (z : EuclideanSpace ℝ n) :
    let xHat := (moorePenroseMatrix C).toEuclideanLin y
    ‖C.toEuclideanLin xHat - y‖ ≤ ‖C.toEuclideanLin z - y‖ ∧
      (‖C.toEuclideanLin xHat - y‖ = ‖C.toEuclideanLin z - y‖ ↔
        C.toEuclideanLin z = C.toEuclideanLin xHat) := by
  intro xHat
  let A := C.toEuclideanLin
  let B := (moorePenroseMatrix C).toEuclideanLin
  have hmp : A.IsMoorePenroseInverse B := by
    dsimp only [A, B]
    rw [toEuclideanLin_moorePenroseMatrix]
    exact C.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse
  have horth : ∀ w : EuclideanSpace ℝ n, inner ℝ (A w) (A xHat - y) = 0 := fun w ↦ by
    have hAB_symm := hmp.isSymmetric_comp
    have h1 : inner ℝ (A (B (A w))) y = inner ℝ (A w) (A (B y)) := hAB_symm (A w) y
    rw [hmp.apply_apply_apply w] at h1
    rw [inner_sub_right, sub_eq_zero]
    exact h1.symm
  have hdecomp : A z - y = A (z - xHat) + (A xHat - y) := by
    rw [map_sub]
    abel
  have hpyth : ‖A z - y‖ ^ 2 = ‖A (z - xHat)‖ ^ 2 + ‖A xHat - y‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth (z - xHat), mul_zero, add_zero]
  have hle_sq : ‖A xHat - y‖ ^ 2 ≤ ‖A z - y‖ ^ 2 := by
    rw [hpyth]
    linarith [sq_nonneg ‖A (z - xHat)‖]
  have hle : ‖A xHat - y‖ ≤ ‖A z - y‖ := by
    nlinarith [norm_nonneg (A xHat - y), norm_nonneg (A z - y)]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq_norm
    have h0 : ‖A (z - xHat)‖ ^ 2 = 0 := by linarith [hpyth, congrArg (· ^ 2) heq_norm]
    have hn0 : ‖A (z - xHat)‖ = 0 := sq_eq_zero_iff.mp h0
    have hsub0 : A (z - xHat) = 0 := norm_eq_zero.mp hn0
    rwa [map_sub, sub_eq_zero] at hsub0
  · intro hAz
    rw [hAz]

/-- **Minimum Euclidean norm among all least-squares minimizers.** For every observation
`y : EuclideanSpace ℝ p` and every `z : EuclideanSpace ℝ n` achieving the minimum residual norm
`‖C.toEuclideanLin z - y‖ = ‖C.toEuclideanLin ((moorePenroseMatrix C).toEuclideanLin y) - y‖`,
we have `‖(moorePenroseMatrix C).toEuclideanLin y‖ ≤ ‖z‖`, with equality if and only if
`z = (moorePenroseMatrix C).toEuclideanLin y`. -/
theorem norm_moorePenroseMatrix_le_of_eq_residual (C : Matrix p n ℝ)
    (y : EuclideanSpace ℝ p) {z : EuclideanSpace ℝ n}
    (hres : ‖C.toEuclideanLin z - y‖ =
      ‖C.toEuclideanLin ((moorePenroseMatrix C).toEuclideanLin y) - y‖) :
    let xHat := (moorePenroseMatrix C).toEuclideanLin y
    ‖xHat‖ ≤ ‖z‖ ∧ (‖xHat‖ = ‖z‖ ↔ z = xHat) := by
  intro xHat
  let A := C.toEuclideanLin
  let B := (moorePenroseMatrix C).toEuclideanLin
  have hmp : A.IsMoorePenroseInverse B := by
    dsimp only [A, B]
    rw [toEuclideanLin_moorePenroseMatrix]
    exact C.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse
  have hAz : A z = A xHat :=
    (norm_toEuclideanLin_moorePenroseMatrix_sub_le C y z).2.mp hres.symm
  have hBA_symm := hmp.isSymmetric_comp'
  have hxHat_eq : xHat = B (A z) := by
    dsimp only [xHat]
    rw [hAz, hmp.apply_apply_apply' y]
  have horth : inner ℝ xHat (z - xHat) = 0 := by
    have hA_diff : A (z - xHat) = 0 := by rw [map_sub, hAz, sub_self]
    calc inner ℝ xHat (z - xHat)
        = inner ℝ (B (A z)) (z - xHat) := by rw [← hxHat_eq]
      _ = inner ℝ z (B (A (z - xHat))) := hBA_symm z (z - xHat)
      _ = 0 := by rw [hA_diff, map_zero, inner_zero_right]
  have hdecomp : z = xHat + (z - xHat) := by abel
  have hpyth : ‖z‖ ^ 2 = ‖xHat‖ ^ 2 + ‖z - xHat‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hle : ‖xHat‖ ≤ ‖z‖ := by
    have hsq : ‖xHat‖ ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z - xHat‖]
    nlinarith [norm_nonneg xHat, norm_nonneg z]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq_norm
    have h0 : ‖z - xHat‖ ^ 2 = 0 := by linarith [hpyth, congrArg (· ^ 2) heq_norm]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro hz
    rw [hz]

/-- **Strict information loss when `Fintype.card p < Fintype.card n` (`p < n`).** Whenever fewer
observations than state variables are available, `C` has a nontrivial nullspace (`∃ v ≠ 0,
C *ᵥ v = 0`) and the pseudoinverse static reconstruction `(moorePenroseMatrix C * C) *ᵥ x` is not
injective (cannot recover all states `x : n → ℝ`). -/
theorem exists_ne_zero_mulVec_eq_zero_of_card_lt (C : Matrix p n ℝ)
    (hp : Fintype.card p < Fintype.card n) :
    (∃ v : n → ℝ, v ≠ 0 ∧ C.mulVec v = 0 ∧ (moorePenroseMatrix C * C).mulVec v = 0) ∧
      ¬ Function.Injective (fun x : n → ℝ ↦ (moorePenroseMatrix C * C).mulVec x) := by
  have hfinrank : Module.finrank ℝ (p → ℝ) < Module.finrank ℝ (n → ℝ) := by
    simpa only [Module.finrank_pi] using hp
  have hker_ne : LinearMap.ker C.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hfinrank
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hCv : C.mulVec v = 0 := hv_ker
  have hCCv : (moorePenroseMatrix C * C).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hCv, Matrix.mulVec_zero]
  refine ⟨⟨v, hv_ne, hCv, hCCv⟩, fun hinj ↦ hv_ne ?_⟩
  exact hinj (by simpa only [Matrix.mulVec_zero] using hCCv)

end MoorePenroseEstimation

end Papers.arxiv_2506_16987
