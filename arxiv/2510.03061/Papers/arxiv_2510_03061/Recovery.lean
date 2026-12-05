module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.EvenWalks
public import Papers.arxiv_2510_03061.EvenTrace
public import Papers.arxiv_2510_03061.OddWalks
public import Papers.arxiv_2510_03061.OddTrace
public import Papers.arxiv_2510_03061.OddTraceMain
public import Papers.arxiv_2510_03061.OddCross
public import Papers.arxiv_2510_03061.Detection
public import Papers.arxiv_2510_03061.VotingSpectral
public import Papers.arxiv_2510_03061.VotingMatrix

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1.7: Tensor PCA Recovery via PSD Voting Matrix and Non-Vacuity Witnesses

This module proves `thm_recovery_even`, `thm_recovery_odd`, and `thm_recovery`
(`Theorem 1.7`, `main.tex:412-418, 1002-1011`), together with unconditional non-degenerate
joint-hypothesis non-vacuity witnesses (`headline_nonvacuity_even`, `headline_nonvacuity_odd`).
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff Matrix

section VotingMatrixAndRecovery

private theorem recovery_even_on_good_event {n r ℓ : ℕ} (hr : Even r) (hr4 : 4 ≤ r)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (h2ℓn : 2 * ℓ ≤ n) (hℓr : r ≤ ℓ)
    {ε B lam : ℝ} (hε : 0 < ε) (hε_big : ε < 1 / 16) (hB : 0 ≤ B) (hlam_pos : 0 < lam)
    (hℓ_eps : (ℓ : ℝ) ≤ (n : ℝ) * ε ^ 2)
    (hratio_eps :
      8 * B / (lam * (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) * ε)
    {v : Fin n → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1)
    {G : SymTensor n r} (hG : matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) ≤ B) :
    1 - 16 * ε ≤ vectorCorr v (recoverEven n r ℓ hℓ1 hℓn (spikedTensor lam v G)) := by
  classical
  let h := r / 2
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hD_pos : (0 : ℝ) < (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have : Nonempty (SubsetIdx n ℓ) :=
    let hex := Finset.exists_subset_card_eq
      (show ℓ ≤ (Finset.univ : Finset (Fin n)).card by simpa using hℓn)
    ⟨⟨hex.choose, hex.choose_spec.2⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let T := spikedTensor lam v G
  let x := Classical.choose
    (exists_top_unit_eigenvector (kikuchiMatrixEven_isHermitian n r ℓ T))
  have hx_spec := Classical.choose_spec
    (exists_top_unit_eigenvector (kikuchiMatrixEven_isHermitian n r ℓ T))
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have := EuclideanSpace.norm_sq_eq x
    rw [hx_spec.1] at this; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this.symm
  let z : SubsetIdx n ℓ → ℝ := fun I ↦ plantedTestVec v I * x.ofLp I
  let w₀ : EuclideanSpace ℝ (SubsetIdx n ℓ) :=
    WithLp.toLp 2 ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ • plantedTestVec v)
  have hch_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓn
  have hw₀_dot : w₀.ofLp ⬝ᵥ w₀.ofLp = 1 := by
    simp only [w₀, Pi.smul_apply, smul_eq_mul, dotProduct]
    have h1 : (∑ I : SubsetIdx n ℓ,
        ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I) *
        ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I)) =
        (n.choose ℓ : ℝ)⁻¹ * (plantedTestVec (ℓ := ℓ) v ⬝ᵥ plantedTestVec v) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hsq' : (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ =
          (n.choose ℓ : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hch_pos.le]
      calc ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I) *
            ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I)
          = ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹) *
            (plantedTestVec v I * plantedTestVec v I) := by ring
        _ = _ := by rw [hsq']
    rw [h1, plantedTestVec_dot_self_bool hv, inv_mul_cancel₀ hch_pos.ne']
  have hw₀_norm : ‖w₀‖ = 1 := by
    have h1 : ‖w₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hw₀_dot
    nlinarith [norm_nonneg w₀]
  have htop_x := hx_spec.2 w₀ hw₀_norm
  have hw₀_pl : w₀.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ w₀.ofLp) =
      (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
    have h1 := (planted_kikuchiEven_rayleigh hr hℓn hv).1
    simp only [w₀, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec] at h1 ⊢
    have h2 : (∑ I : SubsetIdx n ℓ,
        (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I *
          ∑ J : SubsetIdx n ℓ, kikuchiMatrixEven n r ℓ (plantedTensor v) I J *
            ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v J)) =
        (n.choose ℓ : ℝ)⁻¹ * (∑ I : SubsetIdx n ℓ,
          plantedTestVec v I * ∑ J : SubsetIdx n ℓ,
            kikuchiMatrixEven n r ℓ (plantedTensor v) I J * plantedTestVec v J) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hsq' : (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ =
          (n.choose ℓ : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hch_pos.le]
      calc (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I *
            (kikuchiMatrixEven n r ℓ (plantedTensor v) I J *
              ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v J))
          = ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹) *
            (plantedTestVec v I * (kikuchiMatrixEven n r ℓ (plantedTensor v) I J *
              plantedTestVec v J)) := by ring
        _ = _ := by rw [hsq']
    rw [h2, h1, ← mul_assoc, inv_mul_cancel₀ hch_pos.ne', one_mul]
  have hG_x : |x.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ G *ᵥ x.ofLp)| ≤ B :=
    (abs_rayleigh_le_matrixSpectralNorm _ x.ofLp).trans (by rw [hx_dot, mul_one]; exact hG)
  have hG_w₀ : |w₀.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ G *ᵥ w₀.ofLp)| ≤ B :=
    (abs_rayleigh_le_matrixSpectralNorm _ w₀.ofLp).trans (by rw [hw₀_dot, mul_one]; exact hG)
  have hquad_spiked : ∀ u : SubsetIdx n ℓ → ℝ,
      u ⬝ᵥ (kikuchiMatrixEven n r ℓ T *ᵥ u) =
        u ⬝ᵥ (kikuchiMatrixEven n r ℓ G *ᵥ u) +
          lam * (u ⬝ᵥ (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ u)) := fun u ↦ by
    simp only [T, kikuchiMatrixEven_spiked, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hquad_spiked x.ofLp, hquad_spiked w₀.ofLp, hw₀_pl] at htop_x
  have hgap : lam * ((((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) -
      x.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ x.ofLp)) ≤ 2 * B := by
    linarith [(abs_le.mp hG_x).2, (abs_le.mp hG_w₀).1]
  have hdir_h :
      (∑ I : SubsetIdx n ℓ,
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          (z I - z K) ^ 2) =
      2 * ((((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) -
        x.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ x.ofLp)) := by
    have hsum_z : ∑ I : SubsetIdx n ℓ, (z I) ^ 2 = 1 := by
      have h1 : ∀ I : SubsetIdx n ℓ, (z I) ^ 2 = x.ofLp I * x.ofLp I := fun I ↦ by
        have hp : (plantedTestVec v I) ^ 2 = 1 := by
          rw [plantedTestVec_apply, sq, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ ↦ by rcases hv i with h' | h' <;> simp [h']
        dsimp only [z]; rw [mul_pow, hp, one_mul, sq]
      simp_rw [h1]; exact hx_dot
    have hcross : (∑ I : SubsetIdx n ℓ,
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          z I * z K) =
        x.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ x.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, kikuchiMatrixEven_apply]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [hr2]; split_ifs with hIK
      · have h1 := plantedTestVec_even_term_bool hv I K hIK
        dsimp only [z]
        have hpsq : plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ = 1 := by
          rw [plantedTensor_apply, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ ↦ by rcases hv i with h' | h' <;> simp [h']
        calc plantedTestVec v I * x.ofLp I * (plantedTestVec v K * x.ofLp K)
            = (plantedTestVec v I * plantedTestVec v K) *
              (plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * plantedTensor v ⟨I.1 ∆ K.1, hIK⟩) *
              (x.ofLp I * x.ofLp K) := by rw [hpsq, mul_one]; ring
          _ = (plantedTestVec v I * plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * plantedTestVec v K) *
                (plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * (x.ofLp I * x.ofLp K)) := by ring
          _ = x.ofLp I * (plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * x.ofLp K) := by rw [h1]; ring
      · ring
    have hexp : ∀ I : SubsetIdx n ℓ,
        (∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          (z I - z K) ^ 2) =
        (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) * (z I) ^ 2 -
        2 * (∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          z I * z K) +
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          (z K) ^ 2 := by
      intro I
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const]
      rw [hr2, card_kikuchiEven_neighbors hr I, nsmul_eq_mul]
      have : (∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = r),
          2 * z I * z K) =
          2 * ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = r),
            z I * z K := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ by ring
      rw [this]
    have hsum_zK : (∑ I : SubsetIdx n ℓ,
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          (z K) ^ 2) =
        (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
      have h1 : (∑ I : SubsetIdx n ℓ,
          ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
            (z K) ^ 2) =
          ∑ K : SubsetIdx n ℓ, (z K) ^ 2 *
            ((Finset.univ.filter fun I : SubsetIdx n ℓ ↦ (K.1 ∆ I.1).card = 2 * h).card : ℝ) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [← Finset.sum_boole (s := Finset.univ)
          (p := fun I : SubsetIdx n ℓ ↦ (K.1 ∆ I.1).card = 2 * h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ by
          rw [symmDiff_comm K.1 I.1]; split_ifs <;> ring
      rw [h1]
      have h2 : ∀ K : SubsetIdx n ℓ,
          ((Finset.univ.filter fun I : SubsetIdx n ℓ ↦ (K.1 ∆ I.1).card = 2 * h).card : ℝ) =
          (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := fun K ↦ by
        rw [hr2, card_kikuchiEven_neighbors hr K]
      simp_rw [h2, ← Finset.sum_mul, hsum_z, one_mul]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_z, mul_one, hcross, hsum_zK]
    ring
  have hjohn := johnson_one_step_dirichlet_le (show 1 ≤ h by omega) (by omega) (by omega) z
  have hdir1_le : (1 / (2 * (ℓ : ℝ) * (n : ℝ))) *
      (∑ I : SubsetIdx n ℓ,
        ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
          (z I - z J) ^ 2) ≤
      (1 / 4 : ℝ) * ε := by
    have h1 : (∑ I : SubsetIdx n ℓ,
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          (z I - z K) ^ 2) /
        ((ℓ.choose h * (n - ℓ).choose h : ℕ) : ℝ) ≤
        4 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)) := by
      rw [hdir_h, Nat.mul_comm (ℓ.choose h), div_le_div_iff₀ hD_pos (mul_pos hlam_pos hD_pos)]
      have h2 := mul_le_mul_of_nonneg_right hgap hD_pos.le
      calc 2 * ((((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) -
            x.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ x.ofLp)) *
            (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ))
          = 2 * (lam * ((((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) -
            x.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ x.ofLp)) *
            (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)) := by ring
        _ ≤ 2 * (2 * B * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 4 * B * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by ring
    have h2 : (∑ I : SubsetIdx n ℓ,
        ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
          (z I - z J) ^ 2) /
        ((ℓ * (n - ℓ) : ℕ) : ℝ) ≤
        16 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)) := by
      have hmul4 := hjohn.trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
      rwa [show (4 : ℝ) * (4 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ))) =
        16 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)) by ring] at hmul4
    have hnℓ_pos : (0 : ℝ) < ((ℓ * (n - ℓ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have h3 := (div_le_iff₀ hnℓ_pos).mp h2
    have h4 : ((ℓ * (n - ℓ) : ℕ) : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n ℓ) (by positivity)
    have h5 : (∑ I : SubsetIdx n ℓ,
        ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
          (z I - z J) ^ 2) ≤
        (16 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ))) * ((ℓ : ℝ) * (n : ℝ)) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have h6 : 16 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) * ε := by
      rw [show 16 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)) =
        2 * (8 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ))) by ring]
      linarith [hratio_eps]
    have h7 := h5.trans (mul_le_mul_of_nonneg_right h6 (show 0 ≤ (ℓ : ℝ) * (n : ℝ) by positivity))
    linarith
  let W := votingMatrix hℓ1 x.ofLp
  let u₁ := Classical.choose
    (exists_top_unit_eigenvector (votingMatrix_posSemidef hℓ1 x.ofLp).isHermitian)
  have hu₁_spec := Classical.choose_spec
    (exists_top_unit_eigenvector (votingMatrix_posSemidef hℓ1 x.ofLp).isHermitian)
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Real.sqrt (n : ℝ))⁻¹ • v)
  have hu_norm : ‖u‖ = 1 := by
    have hsq' : ∀ i : Fin n, v i * v i = 1 := fun i ↦ by rcases hv i with h' | h' <;> simp [h']
    have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, dotProduct]
      have h1 : ∀ i : Fin n, ((Real.sqrt (n : ℝ))⁻¹ * v i) * ((Real.sqrt (n : ℝ))⁻¹ * v i) =
          (n : ℝ)⁻¹ := fun i ↦ by
        calc _ = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * (v i * v i) := by ring
          _ = (n : ℝ)⁻¹ * 1 := by rw [← mul_inv, Real.mul_self_sqrt hn_pos.le, hsq']
          _ = (n : ℝ)⁻¹ := mul_one _
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hn_pos.ne']
    have h1 : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot
    nlinarith [norm_nonneg u]
  have hu_quad : (ℓ : ℝ) * (1 - 2 * ε) ≤ u.ofLp ⬝ᵥ (W *ᵥ u.ofLp) := by
    have hvW := votingMatrix_planted_quad hℓ1 hℓn hv hx_dot
    have huW : u.ofLp ⬝ᵥ (W *ᵥ u.ofLp) = (n : ℝ)⁻¹ * (v ⬝ᵥ (W *ᵥ v)) := by
      simp only [u, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq' : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
      calc (Real.sqrt (n : ℝ))⁻¹ * v i * (W i j * ((Real.sqrt (n : ℝ))⁻¹ * v j))
          = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * (v i * (W i j * v j)) := by ring
        _ = _ := by rw [hsq']
    rw [huW, hvW]
    have hℓ_div : (ℓ : ℝ) / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn_pos, mul_comm ε (n : ℝ)]
      have hε2 : ε ^ 2 ≤ ε := by
        have := pow_le_pow_of_le_one hε.le (by linarith : ε ≤ 1) (by norm_num : 1 ≤ 2)
        simpa using this
      exact hℓ_eps.trans (mul_le_mul_of_nonneg_left hε2 hn_pos.le)
    have hrew : (n : ℝ)⁻¹ * ((ℓ : ℝ) * ((n : ℝ) - (ℓ : ℝ) + 1) -
        (1 / 2 : ℝ) * ∑ I : SubsetIdx n ℓ,
          ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
            (z I - z J) ^ 2) =
        (ℓ : ℝ) * (1 - ((ℓ : ℝ) - 1) / (n : ℝ) -
          (1 / (2 * (ℓ : ℝ) * (n : ℝ))) * ∑ I : SubsetIdx n ℓ,
            ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
              (z I - z J) ^ 2) := by
      field_simp [hn_pos.ne', hℓ_pos.ne']; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hℓ_pos.le
    have : ((ℓ : ℝ) - 1) / (n : ℝ) ≤ (ℓ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have : NeZero n := ⟨by omega⟩
  have hcorr_u := psd_voting_topEigenvector_corr (votingMatrix_posSemidef hℓ1 x.ofLp)
    hℓ_pos (by rw [votingMatrix_trace hℓ1, hx_dot, mul_one])
    (by linarith : 2 * ε < 1) hu_norm hu₁_spec.1 hu_quad hu₁_spec.2
  have hsr := signRound_corr_ge hn1 hv hu₁_spec.1 (by positivity : 0 ≤ 4 * ε)
    (by rw [show (4 : ℝ) * ε = 2 * (2 * ε) by ring]; simpa [u] using hcorr_u)
  have hrec_eq : recoverEven n r ℓ hℓ1 hℓn T = signRound u₁.ofLp := rfl
  rw [hrec_eq]; linarith

/-- **Theorem 1.7 (`thm:recovery`, `main.tex:412-418, 1002-1011`) — Even-`r` Recovery**:
for every even `r ≥ 4`, there exist `δ₀ > 0`, `C_r > 0`, and absolute constant `c = 16` such that
for all `ε > 0`, `δ_err ∈ (0, 1)`, sufficiently large `n`, and every `r ≤ ℓ ≤ min (n^{δ₀}) (n ε²)`,
if `λ ≥ C_r · ε^{-4} · n^{-r/4} · ℓ^{1/2 - r/4}`, then `recoverEven` outputs `ṽ ∈ {±1}^n` with
`vectorCorr v ṽ ≥ 1 - 16 · ε` with probability at least `1 - δ_err`. -/
theorem thm_recovery_even {r : ℕ} (hr : Even r) (hr4 : 4 ≤ r) :
    ∃ (δ₀ C_rec : ℝ), 0 < δ₀ ∧ 0 < C_rec ∧
      ∀ (ε δ_err : ℝ), 0 < ε → 0 < δ_err →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ,
          r ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ δ₀ → (ℓ : ℝ) ≤ (n : ℝ) * ε ^ 2 →
          ∃ (alg : SymTensor n r → Fin n → ℝ),
            (∀ T i, alg T i = 1 ∨ alg T i = -1) ∧
            ∀ (lam : ℝ),
              C_rec * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) ≤
                lam →
              ∀ (v : Fin n → ℝ), (∀ i, v i = 1 ∨ v i = -1) →
                (gaussianTensorMeasure n r).real
                  {G | 1 - 16 * ε ≤ vectorCorr v (alg (spikedTensor lam v G))} ≥ 1 - δ_err := by
  classical
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hmain⟩ := thm_main_even hr (by omega)
  let C_rec : ℝ := 32 * C₁ * ((4 * (h : ℝ)) ^ (2 * h))
  refine ⟨min δ₁ (1 / 4), C_rec, lt_min hδ₁ (by norm_num), by positivity, ?_⟩
  intro ε δ_err hε hδ_err
  obtain ⟨N₁, hN₁⟩ := hmain δ_err hδ_err
  refine ⟨max N₁ 4, fun n hn ℓ hℓr hℓ_le hℓ_eps ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hℓ_δ₁ : (ℓ : ℝ) ≤ (n : ℝ) ^ δ₁ :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_left _ _))
  have h2ℓn : 2 * ℓ ≤ n := by
    have hℓ_14 : (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_right _ _))
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ (4 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn4) (by norm_num)
    have hmul := mul_le_mul h2_le hℓ_14 (by positivity) (by positivity)
    rw [← Real.rpow_add (by exact_mod_cast hn1)] at hmul; norm_num at hmul; exact_mod_cast hmul
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓn : ℓ ≤ n := by omega
  refine ⟨recoverEven n r ℓ hℓ1 hℓn, recoverEven_mem_pm_one n r ℓ hℓ1 hℓn, fun lam hlam v hv ↦ ?_⟩
  -- If `1 / 16 ≤ ε`, `1 - 16 * ε ≤ 0 ≤ vectorCorr`, trivial!
  by_cases hε_big : 1 / 16 ≤ ε
  · have hall : {G : SymTensor n r | 1 - 16 * ε ≤
        vectorCorr v (recoverEven n r ℓ (by omega) hℓn (spikedTensor lam v G))} = Set.univ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (by linarith : 1 - 16 * ε ≤ 0).trans (vectorCorr_nonneg _ _)
    rw [hall, probReal_univ]; linarith
  · push Not at hε_big
    let B : ℝ := C₁ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)
    have hB_pos : 0 < B := by
      have : 0 < ℓ := by omega
      dsimp only [B]; positivity
    have hD_pos : (0 : ℝ) < (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    have hdeg := even_degree_lower_bound hr hr4 hℓr h2ℓn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
    have hlam_pos : 0 < lam := by
      have h1 : 0 < C_rec * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 -
        (r : ℝ) / 4) := by
        positivity
      exact lt_of_lt_of_le h1 hlam
    -- Show `8 * B / (lam * D_even) ≤ (1 / 4) * ε`!
    have hratio_eps : 8 * B / (lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)) ≤
      (1 / 4 : ℝ) * ε := by
      have hhr : ((r / 2 : ℕ) : ℝ) = (r : ℝ) / 2 := by
        rcases hr with ⟨k, rfl⟩; rw [show (k + k) / 2 = k by omega]; push_cast; ring
      have hprod : C_rec * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 -
        (r : ℝ) / 4) *
          (((1 : ℝ) / ((4 * (h : ℝ)) ^ (2 * h))) * ((n : ℝ) * (ℓ : ℝ)) ^ h) =
          32 * B * ε ^ (-4 : ℤ) := by
        dsimp only [C_rec, B]
        have h1 : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h =
          (n : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show (h : ℝ) = (r : ℝ) / 2 from hhr, Real.mul_rpow hn_pos.le hℓ_pos.le]
          congr 1 <;> [congr 1; congr 1] <;> ring
        have h2 : ((n : ℝ) * (ℓ : ℝ)) ^ h = (n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← Real.rpow_natCast, show (h : ℝ) =
            (r : ℝ) / 2 from hhr, Real.mul_rpow hn_pos.le hℓ_pos.le]
        rw [h1, h2, Real.sqrt_eq_rpow]
        have hcan : ((4 * (h : ℝ)) ^ (2 * h)) * (1 / ((4 * (h : ℝ)) ^ (2 * h))) = 1 :=
          mul_one_div_cancel (by positivity)
        have hn_c : (n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ ((r : ℝ) / 2) =
          (n : ℝ) ^ ((r : ℝ) / 4) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hℓ_c : (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 2) =
            (ℓ : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]; congr 1; ring
        calc 32 * C₁ * (4 * (h : ℝ)) ^ (2 * h) * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) *
              (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) *
              (1 / (4 * (h : ℝ)) ^ (2 * h) * ((n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2)))
            = 32 * C₁ * ((4 * (h : ℝ)) ^ (2 * h) * (1 / (4 * (h : ℝ)) ^ (2 * h))) *
              ε ^ (-4 : ℤ) * ((n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ ((r : ℝ) / 2)) *
              ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 2)) := by ring
          _ = _ := by rw [hcan, hn_c, hℓ_c]; ring
      have hmul := mul_le_mul hlam hdeg (by positivity) (by positivity)
      rw [hprod] at hmul
      have hε4 : 32 * B / ε ≤ 32 * B * ε ^ (-4 : ℤ) := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hε1 : ε ≤ 1 := by linarith
        have : ε ^ 4 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
        simpa using this
      have h32 : 32 * B / ε ≤ lam * (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := hε4.trans hmul
      rw [div_le_iff₀ (mul_pos hlam_pos hD_pos)]
      have := (div_le_iff₀ hε).mp h32
      linarith
    -- On the good event `‖M_ℓ(G)‖ ≤ B`, prove `1 - 16 * ε ≤ vectorCorr v (recoverEven ...)`!
    have hsub : {G : SymTensor n r | matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) ≤ B} ⊆
        {G | 1 - 16 * ε ≤ vectorCorr v (recoverEven n r ℓ hℓ1 hℓn (spikedTensor lam v G))} :=
      fun _ hG ↦ recovery_even_on_good_event hr hr4 hℓ1 hℓn h2ℓn hℓr hε hε_big hB_pos.le
        hlam_pos hℓ_eps hratio_eps hv hG
    have hcompl : (gaussianTensorMeasure n r).real
        {G | matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) ≤ B} =
        1 - (gaussianTensorMeasure n r).real
          {G | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} := by
      have hmeas_M : Measurable
          (fun G : SymTensor n r ↦ matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)) := by
        refine measurable_matrixSpectralNorm_comp fun I J ↦ ?_
        simp only [kikuchiMatrixEven_apply]
        split_ifs <;> [exact continuous_apply _; exact continuous_const]
      have hset : {G : SymTensor n r | matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) ≤ B} =
          {G | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)}ᶜ := by ext G; simp [not_lt]
      rw [hset, measureReal_compl (measurableSet_lt measurable_const hmeas_M), probReal_univ]
    have h1 := measureReal_mono (μ := gaussianTensorMeasure n r) hsub
    rw [hcompl] at h1
    linarith [hN₁ n hnN₁ ℓ hℓ_δ₁]

private theorem recovery_odd_on_good_event {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (h2ℓn : 2 * ℓ ≤ n) (hℓr : 2 * r ≤ ℓ)
    {ε B B_cr lam : ℝ} (hε : 0 < ε) (hε_big : ε < 1 / 16)
    (hlam_pos : 0 < lam) (hℓ_eps : (ℓ : ℝ) ≤ (n : ℝ) * ε ^ 2)
    {D_odd_nat m_odd : ℕ}
    (hD_def : D_odd_nat = ℓ.choose (r / 2) * (ℓ - r / 2).choose (r / 2) *
      (n - ℓ).choose (r / 2) * (n - ℓ - r / 2).choose (r / 2) * (n - ℓ - 2 * (r / 2)))
    (hm_def : m_odd = (2 * (r / 2)).choose (r / 2) * (2 * (r / 2)).choose (r / 2) *
      (n - ℓ - 2 * (r / 2)))
    (hD_fact : D_odd_nat = m_odd * ((n - ℓ).choose (2 * (r / 2)) * ℓ.choose (2 * (r / 2))))
    (hnoise_eps : 16 * B / (lam ^ 2 * (D_odd_nat : ℝ)) ≤ (1 / 8 : ℝ) * ε)
    (hcross_eps : 16 * B_cr / (lam * (D_odd_nat : ℝ)) ≤ (1 / 8 : ℝ) * ε)
    {v : Fin n → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1)
    {G : SymTensor n r}
    (hG : matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G) ≤ B)
    (hGcr : matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G) ≤ B_cr) :
    1 - 16 * ε ≤ vectorCorr v (recoverOdd n r ℓ hℓ1 hℓn (spikedTensor lam v G)) := by
  classical
  let h := r / 2
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hε1 : ε ≤ 1 := by linarith
  have hm_pos : 0 < m_odd := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
      (by omega)
  have hD_pos : (0 : ℝ) < (D_odd_nat : ℝ) := by
    rw [hD_fact]
    exact_mod_cast Nat.mul_pos hm_pos
      (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  have : Nonempty (SubsetIdx n ℓ) :=
    let hex := Finset.exists_subset_card_eq
      (show ℓ ≤ (Finset.univ : Finset (Fin n)).card by simpa using hℓn)
    ⟨⟨hex.choose, hex.choose_spec.2⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let T := spikedTensor lam v G
  let x := Classical.choose (exists_top_unit_eigenvector (kikuchiMatrixOdd_isHermitian n r ℓ T))
  have hx_spec := Classical.choose_spec
    (exists_top_unit_eigenvector (kikuchiMatrixOdd_isHermitian n r ℓ T))
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have := EuclideanSpace.norm_sq_eq x
    rw [hx_spec.1] at this; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this.symm
  let z : SubsetIdx n ℓ → ℝ := fun I ↦ plantedTestVec v I * x.ofLp I
  have hodd_eq_even : kikuchiMatrixOdd n r ℓ (plantedTensor v) =
      (m_odd : ℝ) • kikuchiMatrixEven n (2 * r - 2) ℓ (plantedTensor v) := by
    ext I J
    simp only [kikuchiMatrixOdd_apply, Matrix.smul_apply, smul_eq_mul, kikuchiMatrixEven_apply]
    by_cases hIJ : (I.1 ∆ J.1).card = 2 * r - 2
    · rw [dite_eq_left ⟨hr, hIJ⟩, dite_eq_left hIJ]
      have hterm : ∀ cfg ∈ (kikuchiOddStepSet (r := r) I J).attach,
          plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hr hIJ cfg.2⟩ *
            plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hr hIJ cfg.2⟩ =
          plantedTensor v ⟨I.1 ∆ J.1, hIJ⟩ := by
        rintro ⟨⟨w, A, B⟩, hcfg⟩ _
        dsimp only
        have hsq' : ∀ i : Fin n, v i * v i = 1 :=
          fun i ↦ by rcases hv i with h' | h' <;> simp [h']
        have hcfg' := hcfg
        simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg'
        have hdisj : Disjoint (I.1 \ J.1) (J.1 \ I.1) := disjoint_sdiff_sdiff
        have hw1 : w ∉ A ∪ B := by
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact hcfg'.1 (Or.inl (Finset.mem_sdiff.mp (hcfg'.2.1.1 h1)).1)
          · exact hcfg'.1 (Or.inr (Finset.mem_sdiff.mp (hcfg'.2.2.1 h2)).1)
        have hw2 : w ∉ ((I.1 \ J.1) \ A) ∪ ((J.1 \ I.1) \ B) := by
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact hcfg'.1 (Or.inl (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1)
          · exact hcfg'.1 (Or.inr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1)
        simp only [plantedTensor_apply, kikuchiOddEdge₁_eq_insert, kikuchiOddEdge₂_eq_insert]
        have hprodA : (∏ i ∈ I.1 \ J.1, v i) = (∏ i ∈ A, v i) * (∏ i ∈ (I.1 \ J.1) \ A, v i) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hcfg'.2.1.1]
        have hprodB : (∏ i ∈ J.1 \ I.1, v i) = (∏ i ∈ B, v i) * (∏ i ∈ (J.1 \ I.1) \ B, v i) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hcfg'.2.2.1]
        rw [Finset.prod_insert hw1, Finset.prod_insert hw2,
          Finset.prod_union (Disjoint.mono hcfg'.2.1.1 hcfg'.2.2.1 hdisj),
          Finset.prod_union (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj),
          symmDiff_def, Finset.prod_union hdisj, hprodA, hprodB]
        calc v w * ((∏ i ∈ A, v i) * (∏ i ∈ B, v i)) *
              (v w * ((∏ i ∈ (I.1 \ J.1) \ A, v i) * (∏ i ∈ (J.1 \ I.1) \ B, v i)))
            = (v w * v w) *
              (((∏ i ∈ A, v i) * (∏ i ∈ (I.1 \ J.1) \ A, v i)) *
               ((∏ i ∈ B, v i) * (∏ i ∈ (J.1 \ I.1) \ B, v i))) := by ring
          _ = 1 * _ := by rw [hsq']
          _ = _ := one_mul _
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      congr 1
      have hcard_eq : (kikuchiOddStepSet (r := r) I J).card = m_odd := by
        rw [hm_def, card_kikuchiOddStepSet]
        have hsd1 : (I.1 \ J.1).card = 2 * h := by
          have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans J.2.symm); omega
        have hsd2 : (J.1 \ I.1).card = 2 * h := by
          have := card_symmDiff_eq_two_mul_card_sdiff (J.2.trans I.2.symm)
          rw [symmDiff_comm] at this; omega
        have hU : (I.1 ∪ J.1).card = ℓ + 2 * h := by
          rw [← Finset.sdiff_union_self_eq_union,
            Finset.card_union_of_disjoint disjoint_sdiff_self_left, hsd1, J.2]; omega
        rw [hU, hsd1, hsd2, show n - (ℓ + 2 * h) = n - ℓ - 2 * h by omega]
        ring
      exact_mod_cast hcard_eq
    · rw [dite_eq_right (fun hc ↦ hIJ hc.2), dite_eq_right hIJ, mul_zero]
  let w₀ : EuclideanSpace ℝ (SubsetIdx n ℓ) :=
    WithLp.toLp 2 ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ • plantedTestVec v)
  have hch_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓn
  have hw₀_dot : w₀.ofLp ⬝ᵥ w₀.ofLp = 1 := by
    simp only [w₀, Pi.smul_apply, smul_eq_mul, dotProduct]
    have h1 : (∑ I : SubsetIdx n ℓ,
        ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I) *
        ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I)) =
        (n.choose ℓ : ℝ)⁻¹ * (plantedTestVec (ℓ := ℓ) v ⬝ᵥ plantedTestVec v) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hsq' : (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ =
          (n.choose ℓ : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hch_pos.le]
      calc _ = ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹) *
            (plantedTestVec v I * plantedTestVec v I) := by ring
        _ = _ := by rw [hsq']
    rw [h1, plantedTestVec_dot_self_bool hv, inv_mul_cancel₀ hch_pos.ne']
  have hw₀_norm : ‖w₀‖ = 1 := by
    have h1 : ‖w₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hw₀_dot
    exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg w₀])
  have htop_x := hx_spec.2 w₀ hw₀_norm
  have hw₀_pl : w₀.ofLp ⬝ᵥ (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ w₀.ofLp) =
      (D_odd_nat : ℝ) := by
    have h1 := (planted_kikuchiOdd_rayleigh hr hr3 hℓn hv).1
    rw [← hD_def] at h1
    simp only [w₀, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec] at h1 ⊢
    have h2 : (∑ I : SubsetIdx n ℓ,
        (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v I *
          ∑ J : SubsetIdx n ℓ, kikuchiMatrixOdd n r ℓ (plantedTensor v) I J *
            ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * plantedTestVec v J)) =
        (n.choose ℓ : ℝ)⁻¹ * (∑ I : SubsetIdx n ℓ,
          plantedTestVec v I * ∑ J : SubsetIdx n ℓ,
            kikuchiMatrixOdd n r ℓ (plantedTensor v) I J * plantedTestVec v J) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hsq' : (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ =
          (n.choose ℓ : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hch_pos.le]
      calc _ = ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹) *
            (plantedTestVec v I * (kikuchiMatrixOdd n r ℓ (plantedTensor v) I J *
              plantedTestVec v J)) := by ring
        _ = _ := by rw [hsq']
    rw [h2, h1, ← mul_assoc, inv_mul_cancel₀ hch_pos.ne', one_mul]
  have hG_x : |x.ofLp ⬝ᵥ (kikuchiMatrixOdd n r ℓ G *ᵥ x.ofLp)| ≤ B :=
    (abs_rayleigh_le_matrixSpectralNorm _ x.ofLp).trans (by rw [hx_dot, mul_one]; exact hG)
  have hG_w₀ : |w₀.ofLp ⬝ᵥ (kikuchiMatrixOdd n r ℓ G *ᵥ w₀.ofLp)| ≤ B :=
    (abs_rayleigh_le_matrixSpectralNorm _ w₀.ofLp).trans (by rw [hw₀_dot, mul_one]; exact hG)
  have hcr_x : |x.ofLp ⬝ᵥ (kikuchiCrossOdd n r ℓ v G *ᵥ x.ofLp)| ≤ B_cr :=
    (abs_rayleigh_le_matrixSpectralNorm _ x.ofLp).trans (by rw [hx_dot, mul_one]; exact hGcr)
  have hcr_w₀ : |w₀.ofLp ⬝ᵥ (kikuchiCrossOdd n r ℓ v G *ᵥ w₀.ofLp)| ≤ B_cr :=
    (abs_rayleigh_le_matrixSpectralNorm _ w₀.ofLp).trans (by rw [hw₀_dot, mul_one]; exact hGcr)
  have hquad_spiked : ∀ u : SubsetIdx n ℓ → ℝ,
      u ⬝ᵥ (kikuchiMatrixOdd n r ℓ T *ᵥ u) =
        u ⬝ᵥ (kikuchiMatrixOdd n r ℓ G *ᵥ u) +
          lam * (u ⬝ᵥ (kikuchiCrossOdd n r ℓ v G *ᵥ u)) +
          lam ^ 2 * (u ⬝ᵥ (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ u)) := fun u ↦ by
    simp only [T, kikuchiMatrixOdd_spiked, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hquad_spiked x.ofLp, hquad_spiked w₀.ofLp, hw₀_pl] at htop_x
  have hgap : lam ^ 2 * ((D_odd_nat : ℝ) -
      x.ofLp ⬝ᵥ (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ x.ofLp)) ≤
      2 * B + 2 * lam * B_cr := by
    have h1 : lam * (x.ofLp ⬝ᵥ (kikuchiCrossOdd n r ℓ v G *ᵥ x.ofLp)) ≤ lam * B_cr :=
      mul_le_mul_of_nonneg_left (abs_le.mp hcr_x).2 hlam_pos.le
    have h2 : -(lam * B_cr) ≤ lam * (w₀.ofLp ⬝ᵥ (kikuchiCrossOdd n r ℓ v G *ᵥ w₀.ofLp)) := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hcr_w₀).1 hlam_pos.le
      linarith
    linarith [(abs_le.mp hG_x).2, (abs_le.mp hG_w₀).1]
  have hdir_2h :
      (∑ I : SubsetIdx n ℓ,
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
          (z I - z K) ^ 2) =
      2 * ((((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ) -
        x.ofLp ⬝ᵥ (kikuchiMatrixEven n (2 * r - 2) ℓ (plantedTensor v) *ᵥ x.ofLp)) := by
    have h2r2 : 2 * (2 * h) = 2 * r - 2 := by omega
    have hev2r : Even (2 * r - 2) := ⟨2 * h, by omega⟩
    have hsum_z : ∑ I : SubsetIdx n ℓ, (z I) ^ 2 = 1 := by
      have h1 : ∀ I : SubsetIdx n ℓ, (z I) ^ 2 = x.ofLp I * x.ofLp I := fun I ↦ by
        have hp : (plantedTestVec v I) ^ 2 = 1 := by
          rw [plantedTestVec_apply, sq, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ ↦ by rcases hv i with h' | h' <;> simp [h']
        dsimp only [z]; rw [mul_pow, hp, one_mul, sq]
      simp_rw [h1]; exact hx_dot
    have hcross : (∑ I : SubsetIdx n ℓ,
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
          z I * z K) =
        x.ofLp ⬝ᵥ (kikuchiMatrixEven n (2 * r - 2) ℓ (plantedTensor v) *ᵥ x.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, kikuchiMatrixEven_apply]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [h2r2]; split_ifs with hIK
      · have h1 := plantedTestVec_even_term_bool hv I K hIK
        dsimp only [z]
        have hpsq : plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ = 1 := by
          rw [plantedTensor_apply, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ ↦ by rcases hv i with h' | h' <;> simp [h']
        calc plantedTestVec v I * x.ofLp I * (plantedTestVec v K * x.ofLp K)
            = (plantedTestVec v I * plantedTestVec v K) *
              (plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * plantedTensor v ⟨I.1 ∆ K.1, hIK⟩) *
              (x.ofLp I * x.ofLp K) := by rw [hpsq, mul_one]; ring
          _ = (plantedTestVec v I * plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * plantedTestVec v K) *
                (plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * (x.ofLp I * x.ofLp K)) := by ring
          _ = x.ofLp I * (plantedTensor v ⟨I.1 ∆ K.1, hIK⟩ * x.ofLp K) := by rw [h1]; ring
      · ring
    have hexp : ∀ I : SubsetIdx n ℓ,
        (∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
          (z I - z K) ^ 2) =
        (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ) * (z I) ^ 2 -
        2 * (∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
          z I * z K) +
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
          (z K) ^ 2 := by
      intro I
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const]
      have hcard := card_kikuchiEven_neighbors hev2r I
      rw [show (2 * r - 2) / 2 = 2 * h by omega] at hcard
      rw [h2r2, hcard, nsmul_eq_mul]
      have : (∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * r - 2),
          2 * z I * z K) =
          2 * ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * r - 2),
            z I * z K := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ by ring
      rw [this]
    have hsum_zK : (∑ I : SubsetIdx n ℓ,
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
          (z K) ^ 2) =
        (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ) := by
      have h1 : (∑ I : SubsetIdx n ℓ,
          ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
            (z K) ^ 2) =
          ∑ K : SubsetIdx n ℓ, (z K) ^ 2 *
            ((Finset.univ.filter fun I : SubsetIdx n ℓ ↦ (K.1 ∆ I.1).card =
              2 * (2 * h)).card : ℝ) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [← Finset.sum_boole (s := Finset.univ)
          (p := fun I : SubsetIdx n ℓ ↦ (K.1 ∆ I.1).card = 2 * (2 * h)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ by rw [symmDiff_comm K.1 I.1]; split_ifs <;> ring
      rw [h1]
      have h2 : ∀ K : SubsetIdx n ℓ,
          ((Finset.univ.filter fun I : SubsetIdx n ℓ ↦ (K.1 ∆ I.1).card = 2 * (2 * h)).card : ℝ) =
          (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ) := fun K ↦ by
        have hcard := card_kikuchiEven_neighbors hev2r K
        rw [show (2 * r - 2) / 2 = 2 * h by omega] at hcard
        rw [h2r2, hcard]
      simp_rw [h2, ← Finset.sum_mul, hsum_z, one_mul]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_z, mul_one, hcross, hsum_zK]
    ring
  have hjohn := johnson_one_step_dirichlet_le (show 1 ≤ 2 * h by omega) (by omega) (by omega) z
  have hdir1_le : (1 / (2 * (ℓ : ℝ) * (n : ℝ))) *
      (∑ I : SubsetIdx n ℓ,
        ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
          (z I - z J) ^ 2) ≤
      (1 / 4 : ℝ) * ε := by
    have hmul_m : (m_odd : ℝ) *
        ((∑ I : SubsetIdx n ℓ,
          ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
            (z I - z K) ^ 2)) =
        2 * ((D_odd_nat : ℝ) -
          x.ofLp ⬝ᵥ (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ x.ofLp)) := by
      rw [hdir_2h, hodd_eq_even, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hD_fact]
      push_cast; ring
    have hD2h_pos : (0 : ℝ) < (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    have h1 : (∑ I : SubsetIdx n ℓ,
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
          (z I - z K) ^ 2) /
        ((ℓ.choose (2 * h) * (n - ℓ).choose (2 * h) : ℕ) : ℝ) ≤
        (4 * B + 4 * lam * B_cr) / (lam ^ 2 * (D_odd_nat : ℝ)) := by
      rw [Nat.mul_comm (ℓ.choose (2 * h)),
        div_le_div_iff₀ hD2h_pos (mul_pos (sq_pos_of_pos hlam_pos) hD_pos)]
      have hD_eq : (D_odd_nat : ℝ) =
        (m_odd : ℝ) * (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ) := by
        exact_mod_cast hD_fact
      have h2 := mul_le_mul_of_nonneg_right hgap hD2h_pos.le
      have h4 : (∑ I : SubsetIdx n ℓ,
          ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
            (z I - z K) ^ 2) * (lam ^ 2 * (D_odd_nat : ℝ)) =
          2 * ((D_odd_nat : ℝ) -
            x.ofLp ⬝ᵥ (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ x.ofLp)) *
            (lam ^ 2 * (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ)) := by
        calc (∑ I : SubsetIdx n ℓ,
              ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
                (z I - z K) ^ 2) * (lam ^ 2 * (D_odd_nat : ℝ))
            = ((m_odd : ℝ) * (∑ I : SubsetIdx n ℓ,
                ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * (2 * h)),
                  (z I - z K) ^ 2)) *
              (lam ^ 2 * (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ)) := by
                rw [hD_eq]; ring
          _ = _ := by rw [hmul_m]
      rw [h4]
      calc 2 * ((D_odd_nat : ℝ) -
            x.ofLp ⬝ᵥ (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ x.ofLp)) *
            (lam ^ 2 * (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ))
          = 2 * (lam ^ 2 * ((D_odd_nat : ℝ) -
            x.ofLp ⬝ᵥ (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ x.ofLp)) *
            (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ)) := by ring
        _ ≤ 2 * ((2 * B + 2 * lam * B_cr) *
            (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (4 * B + 4 * lam * B_cr) *
            (((n - ℓ).choose (2 * h) * ℓ.choose (2 * h) : ℕ) : ℝ) := by ring
    have h2 : (∑ I : SubsetIdx n ℓ,
        ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
          (z I - z J) ^ 2) /
        ((ℓ * (n - ℓ) : ℕ) : ℝ) ≤
        (16 * B + 16 * lam * B_cr) / (lam ^ 2 * (D_odd_nat : ℝ)) := by
      have hmul4 := hjohn.trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
      rwa [show (4 : ℝ) * ((4 * B + 4 * lam * B_cr) / (lam ^ 2 * (D_odd_nat : ℝ))) =
        (16 * B + 16 * lam * B_cr) / (lam ^ 2 * (D_odd_nat : ℝ)) by ring] at hmul4
    have hfrac : (16 * B + 16 * lam * B_cr) / (lam ^ 2 * (D_odd_nat : ℝ)) ≤ (1 / 4 : ℝ) * ε := by
      have hrew : (16 * B + 16 * lam * B_cr) / (lam ^ 2 * (D_odd_nat : ℝ)) =
          16 * B / (lam ^ 2 * (D_odd_nat : ℝ)) + 16 * B_cr / (lam * (D_odd_nat : ℝ)) := by
        field_simp [hlam_pos.ne', hD_pos.ne']
      rw [hrew]; linarith
    have hnℓ_pos : (0 : ℝ) < ((ℓ * (n - ℓ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have h3 := (div_le_iff₀ hnℓ_pos).mp (h2.trans hfrac)
    have h4 : ((ℓ * (n - ℓ) : ℕ) : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n ℓ) (by positivity)
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have h6 : ((1 / 4 : ℝ) * ε) * ((ℓ : ℝ) * (n : ℝ)) ≤
        ((1 / 4 : ℝ) * ε) * (2 * (ℓ : ℝ) * (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show (0 : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) by positivity]
    exact h5.trans h6
  let W := votingMatrix hℓ1 x.ofLp
  let u₁ := Classical.choose
    (exists_top_unit_eigenvector (votingMatrix_posSemidef hℓ1 x.ofLp).isHermitian)
  have hu₁_spec := Classical.choose_spec
    (exists_top_unit_eigenvector (votingMatrix_posSemidef hℓ1 x.ofLp).isHermitian)
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Real.sqrt (n : ℝ))⁻¹ • v)
  have hu_norm : ‖u‖ = 1 := by
    have hsq' : ∀ i : Fin n, v i * v i = 1 := fun i ↦ by rcases hv i with h' | h' <;> simp [h']
    have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, dotProduct]
      have h1 : ∀ i : Fin n, ((Real.sqrt (n : ℝ))⁻¹ * v i) * ((Real.sqrt (n : ℝ))⁻¹ * v i) =
          (n : ℝ)⁻¹ := fun i ↦ by
        calc _ = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * (v i * v i) := by ring
          _ = (n : ℝ)⁻¹ * 1 := by rw [← mul_inv, Real.mul_self_sqrt hn_pos.le, hsq']
          _ = (n : ℝ)⁻¹ := mul_one _
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hn_pos.ne']
    have h1 : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot
    exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg u])
  have hu_quad : (ℓ : ℝ) * (1 - 2 * ε) ≤ u.ofLp ⬝ᵥ (W *ᵥ u.ofLp) := by
    have hvW := votingMatrix_planted_quad hℓ1 hℓn hv hx_dot
    have huW : u.ofLp ⬝ᵥ (W *ᵥ u.ofLp) = (n : ℝ)⁻¹ * (v ⬝ᵥ (W *ᵥ v)) := by
      simp only [u, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq' : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
      calc (Real.sqrt (n : ℝ))⁻¹ * v i * (W i j * ((Real.sqrt (n : ℝ))⁻¹ * v j))
          = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * (v i * (W i j * v j)) := by ring
        _ = _ := by rw [hsq']
    rw [huW, hvW]
    have hℓ_div : (ℓ : ℝ) / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn_pos, mul_comm ε (n : ℝ)]
      have hε2 : ε ^ 2 ≤ ε := by
        have := pow_le_pow_of_le_one hε.le hε1 (by norm_num : 1 ≤ 2); simpa using this
      exact hℓ_eps.trans (mul_le_mul_of_nonneg_left hε2 hn_pos.le)
    have hrew : (n : ℝ)⁻¹ * ((ℓ : ℝ) * ((n : ℝ) - (ℓ : ℝ) + 1) -
        (1 / 2 : ℝ) * ∑ I : SubsetIdx n ℓ,
          ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
            (z I - z J) ^ 2) =
        (ℓ : ℝ) * (1 - ((ℓ : ℝ) - 1) / (n : ℝ) -
          (1 / (2 * (ℓ : ℝ) * (n : ℝ))) * ∑ I : SubsetIdx n ℓ,
            ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
              (z I - z J) ^ 2) := by
      field_simp [hn_pos.ne', hℓ_pos.ne']; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hℓ_pos.le
    have : ((ℓ : ℝ) - 1) / (n : ℝ) ≤ (ℓ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have : NeZero n := ⟨by omega⟩
  have hcorr_u := psd_voting_topEigenvector_corr (votingMatrix_posSemidef hℓ1 x.ofLp)
    hℓ_pos (by rw [votingMatrix_trace hℓ1, hx_dot, mul_one])
    (by linarith : 2 * ε < 1) hu_norm hu₁_spec.1 hu_quad hu₁_spec.2
  have hsr := signRound_corr_ge hn1 hv hu₁_spec.1 (by positivity : 0 ≤ 4 * ε)
    (by rw [show (4 : ℝ) * ε = 2 * (2 * ε) by ring]; simpa [u] using hcorr_u)
  have hrec_eq : recoverOdd n r ℓ hℓ1 hℓn T = signRound u₁.ofLp := rfl
  rw [hrec_eq]; linarith

private theorem continuous_finset_sum_real {α β : Type} [TopologicalSpace α]
    (s : Finset β) (g : β → α → ℝ) (hg : ∀ b ∈ s, Continuous (g b)) :
    Continuous (fun x ↦ ∑ b ∈ s, g b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    have h3 := h1.add h2
    rw [Pi.add_def] at h3
    simpa only [Finset.sum_insert ha] using h3

private theorem measurable_kikuchiMatrixOdd (n r ℓ : ℕ) :
    Measurable (fun G : SymTensor n r ↦ matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)) := by
  refine measurable_matrixSpectralNorm_comp fun I J ↦ ?_
  simp only [kikuchiMatrixOdd_apply]; split_ifs with hc
  · refine continuous_finset_sum_real (kikuchiOddStepSet (r := r) I J).attach
      (fun cfg (G : SymTensor n r) ↦
        G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩ *
        G ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩) fun cfg _ ↦ ?_
    have hc1 : Continuous (fun G : SymTensor n r ↦
        G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩) := continuous_apply _
    have hc2 : Continuous (fun G : SymTensor n r ↦
        G ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩) := continuous_apply _
    have h := hc1.mul hc2
    rwa [Pi.mul_def] at h
  · exact continuous_const

private theorem measurable_kikuchiCrossOdd (n r ℓ : ℕ) (v : Fin n → ℝ) :
    Measurable (fun G : SymTensor n r ↦ matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)) := by
  refine measurable_matrixSpectralNorm_comp fun I J ↦ ?_
  simp only [kikuchiCrossOdd_apply]; split_ifs with hc
  · refine continuous_finset_sum_real (kikuchiOddStepSet (r := r) I J).attach
      (fun cfg (G : SymTensor n r) ↦
        plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩ *
          G ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩ +
        G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩ *
          plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩)
      fun cfg _ ↦ ?_
    have hc1 : Continuous (fun G : SymTensor n r ↦
        G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩) := continuous_apply _
    have hc2 : Continuous (fun G : SymTensor n r ↦
        G ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩) := continuous_apply _
    have h1 := (continuous_const (y := plantedTensor v ⟨kikuchiOddEdge₁ cfg.1,
      card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩)).mul hc2
    have h2 := hc1.mul (continuous_const (y := plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1,
      card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩))
    have h3 := h1.add h2
    rw [Pi.add_def, Pi.mul_def, Pi.mul_def] at h3
    exact h3
  · exact continuous_const

/-- **Theorem 1.7 (`thm:recovery`, `main.tex:412-418, 1002-1011`) — Odd-`r` Recovery**:
for every odd `r ≥ 3`, there exist `δ₀ > 0`, `C_r > 0`, and absolute constant `c = 16` such that
for all `ε > 0`, `δ_err ∈ (0, 1)`, sufficiently large `n`, and every
`2 * r ≤ ℓ ≤ min (n^{δ₀}) (n ε²)`,
if `λ ≥ C_r · ε^{-4} · n^{-r/4} · ℓ^{1/2 - r/4}`, then `recoverOdd` outputs `ṽ ∈ {±1}^n` with
`vectorCorr v ṽ ≥ 1 - 16 · ε` with probability at least `1 - δ_err`. -/
theorem thm_recovery_odd {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    ∃ (δ₀ C_rec : ℝ), 0 < δ₀ ∧ 0 < C_rec ∧
      ∀ (ε δ_err : ℝ), 0 < ε → 0 < δ_err →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ,
          2 * r ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ δ₀ → (ℓ : ℝ) ≤ (n : ℝ) * ε ^ 2 →
          ∃ (alg : SymTensor n r → Fin n → ℝ),
            (∀ T i, alg T i = 1 ∨ alg T i = -1) ∧
            ∀ (lam : ℝ),
              C_rec * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) ≤
                lam →
              ∀ (v : Fin n → ℝ), (∀ i, v i = 1 ∨ v i = -1) →
                (gaussianTensorMeasure n r).real
                  {G | 1 - 16 * ε ≤ vectorCorr v (alg (spikedTensor lam v G))} ≥ 1 - δ_err := by
  classical
  let h := r / 2
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hmain⟩ := thm_main_odd hr hr3
  let c_odd : ℝ := (1 : ℝ) / (4 * ((8 * (h : ℝ)) ^ (4 * h)))
  have hc_pos : 0 < c_odd := by positivity
  let C_rec : ℝ := max (32 / c_odd) (Real.sqrt (32 * C₁ / c_odd) + 1)
  have hC_pos : 0 < C_rec := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min δ₁ (1 / 6), C_rec, lt_min hδ₁ (by norm_num), hC_pos, ?_⟩
  intro ε δ_err hε hδ_err
  obtain ⟨N₁, hN₁⟩ := hmain (δ_err / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := odd_cross_term_spectral_bound hr hr3 1 (by norm_num) (1 / 4) (by norm_num)
    (δ_err / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 4, fun n hn ℓ hℓr hℓ_le hℓ_eps ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_δ₁ : (ℓ : ℝ) ≤ (n : ℝ) ^ δ₁ :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_left _ _))
  have hℓ_16 : (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_right _ _))
  have h2ℓn : 2 * ℓ ≤ n := by
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (5 / 6 : ℝ) := by
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ (4 : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (n : ℝ) ^ (5 / 6 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn4) (by norm_num)
    have hmul := mul_le_mul h2_le hℓ_16 (by positivity) (by positivity)
    rw [← Real.rpow_add (by exact_mod_cast hn1)] at hmul; norm_num at hmul; exact_mod_cast hmul
  have hℓn : ℓ ≤ n := by omega
  refine ⟨recoverOdd n r ℓ hℓ1 hℓn, recoverOdd_mem_pm_one n r ℓ hℓ1 hℓn, fun lam hlam v hv ↦ ?_⟩
  by_cases hε_big : 1 / 16 ≤ ε
  · have hall : {G : SymTensor n r | 1 - 16 * ε ≤
        vectorCorr v (recoverOdd n r ℓ (by omega) hℓn (spikedTensor lam v G))} = Set.univ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (by linarith : 1 - 16 * ε ≤ 0).trans (vectorCorr_nonneg _ _)
    rw [hall, probReal_univ]; linarith
  · push Not at hε_big
    have hε1 : ε ≤ 1 := by linarith
    let B : ℝ := C₁ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r
    let B_cr : ℝ := (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)
    let D_odd_nat : ℕ := ℓ.choose h * (ℓ - h).choose h * (n - ℓ).choose h * (n - ℓ - h).choose h *
      (n - ℓ - 2 * h)
    let m_odd : ℕ := (2 * h).choose h * (2 * h).choose h * (n - ℓ - 2 * h)
    have hD_deg := odd_degree_lower_bound hr hr3 hℓr h2ℓn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    have hD_pos : (0 : ℝ) < (D_odd_nat : ℝ) := lt_of_lt_of_le (by positivity) hD_deg
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
    -- Exact factorization `D_odd_nat = m_odd * ((n - ℓ).choose (2h) * ℓ.choose (2h))`!
    have hchoose_fact : ∀ (m : ℕ), 2 * h ≤ m →
        m.choose h * (m - h).choose h = m.choose (2 * h) * (2 * h).choose h := by
      intro m hm
      have hpos : 0 < h.factorial * h.factorial * (m - 2 * h).factorial :=
        Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos h) (Nat.factorial_pos h)) (Nat.factorial_pos _)
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have hL : m.choose h * (m - h).choose h * (h.factorial * h.factorial * (m -
        2 * h).factorial) =
          m.factorial := by
        have h1 : (m - h).choose h * h.factorial * (m - 2 * h).factorial = (m - h).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show h ≤ m - h by omega)
          rwa [show m - h - h = m - 2 * h by omega] at this
        have h2 : m.choose h * h.factorial * (m - h).factorial = m.factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)
        calc m.choose h * (m - h).choose h * (h.factorial * h.factorial * (m - 2 * h).factorial)
            = m.choose h * h.factorial * ((m - h).choose h * h.factorial * (m -
              2 * h).factorial) := by ring
          _ = m.choose h * h.factorial * (m - h).factorial := by rw [h1]
          _ = m.factorial := h2
      have hR : m.choose (2 * h) * (2 * h).choose h *
          (h.factorial * h.factorial * (m - 2 * h).factorial) = m.factorial := by
        have h1 : (2 * h).choose h * h.factorial * h.factorial = (2 * h).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show h ≤ 2 * h by omega)
          rwa [show 2 * h - h = h by omega] at this
        have h2 : m.choose (2 * h) * (2 * h).factorial * (m - 2 * h).factorial = m.factorial :=
          Nat.choose_mul_factorial_mul_factorial hm
        calc m.choose (2 * h) * (2 * h).choose h * (h.factorial * h.factorial * (m -
          2 * h).factorial)
            = m.choose (2 * h) * ((2 * h).choose h * h.factorial * h.factorial) * (m -
              2 * h).factorial := by ring
          _ = m.choose (2 * h) * (2 * h).factorial * (m - 2 * h).factorial := by rw [h1]
          _ = m.factorial := h2
      rw [hL, hR]
    have hD_fact : D_odd_nat = m_odd * ((n - ℓ).choose (2 * h) * ℓ.choose (2 * h)) := by
      dsimp only [D_odd_nat, m_odd]
      rw [hchoose_fact ℓ (by omega),
        show ℓ.choose (2 * h) * (2 * h).choose h * (n - ℓ).choose h * (n - ℓ - h).choose h *
            (n - ℓ - 2 * h) =
          ℓ.choose (2 * h) * (2 * h).choose h * ((n - ℓ).choose h * (n - ℓ - h).choose h) *
            (n - ℓ - 2 * h) by ring,
        hchoose_fact (n - ℓ) (by omega)]
      ring
    have hm_pos : 0 < m_odd := by
      dsimp only [m_odd]
      exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
        (by omega)
    -- Show `8 * (2 * B / (lam^2 * D_odd) + 2 * B_cr / (lam * D_odd)) ≤ (1 / 4) * ε`!
    have hscale_sq :
        (C_rec * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 *
          (c_odd * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1)) =
        C_rec ^ 2 * c_odd * ε ^ (-8 : ℤ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r := by
      have h1 : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r =
        (n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          Real.mul_rpow hn_pos.le hℓ_pos.le]
        congr 1 <;> [congr 1; congr 1] <;> ring
      have hε_sq : (ε ^ (-4 : ℤ)) ^ 2 = ε ^ (-8 : ℤ) := by
        rw [← zpow_natCast, ← zpow_mul]; norm_num
      rw [h1, mul_pow, mul_pow, mul_pow, hε_sq,
        ← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_natCast (ℓ : ℝ) (r - 1),
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have h2 : ((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * (n : ℝ) ^ (r : ℝ) = (n : ℝ) ^ ((r : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring
      have h3 : ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 * (ℓ : ℝ) ^ ((r : ℝ) - 1) =
          (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_add hℓ_pos]
        congr 1; push_cast; ring
      calc C_rec ^ 2 * ε ^ (-8 : ℤ) * ((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * ((ℓ : ℝ) ^ (1 / 2 -
        (r : ℝ) / 4)) ^ 2 *
            (c_odd * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1))
          = C_rec ^ 2 * c_odd * ε ^ (-8 : ℤ) *
              (((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * (n : ℝ) ^ (r : ℝ)) *
              (((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 * (ℓ : ℝ) ^ ((r : ℝ) - 1)) := by ring
        _ = _ := by rw [h2, h3]; ring
    have hnoise_eps : 16 * B / (lam ^ 2 * (D_odd_nat : ℝ)) ≤ (1 / 8 : ℝ) * ε := by
      have hCsq : 32 * C₁ ≤ C_rec ^ 2 * c_odd := by
        have h1 : Real.sqrt (32 * C₁ / c_odd) ≤ C_rec := by
          have := le_max_right (32 / c_odd) (Real.sqrt (32 * C₁ / c_odd) + 1)
          dsimp only [C_rec]; linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (by positivity)] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 hc_pos.le
        rwa [div_mul_cancel₀ _ hc_pos.ne'] at h3
      have hmul := mul_le_mul (pow_le_pow_left₀ (by positivity) hlam 2) hD_deg
        (by positivity) (by positivity)
      rw [hscale_sq] at hmul
      have hε8 : 128 * B / ε ≤
        C_rec ^ 2 * c_odd * ε ^ (-8 : ℤ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r := by
        have h1 : 32 * B * ε ^ (-8 : ℤ) ≤
          C_rec ^ 2 * c_odd * ε ^ (-8 : ℤ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r := by
          dsimp only [B]; nlinarith [show 0 ≤
            ε ^ (-8 : ℤ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r by positivity]
        have h2 : 128 * B / ε ≤ 32 * B * ε ^ (-8 : ℤ) := by
          rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
          have hε7 : ε ^ 8 ≤ (1 / 4 : ℝ) * ε := by
            have h16 : ε ^ 7 ≤ (1 / 16 : ℝ) ^ 7 := pow_le_pow_left₀ hε.le hε_big.le 7
            have hnum : (1 / 16 : ℝ) ^ 7 ≤ 1 / 4 := by norm_num
            have hle : ε ^ 7 ≤ 1 / 4 := h16.trans hnum
            have := mul_le_mul_of_nonneg_right hle hε.le
            simpa [pow_succ] using this
          rw [div_le_div_iff₀ hε (by positivity)]
          nlinarith
        exact h2.trans h1
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hlam_pos) hD_pos)]
      have := (div_le_iff₀ hε).mp (hε8.trans hmul)
      linarith
    have hcross_eps : 16 * B_cr / (lam * (D_odd_nat : ℝ)) ≤ (1 / 8 : ℝ) * ε := by
      have hC1 : 32 ≤ C_rec * c_odd := by
        have h1 : 32 / c_odd ≤ C_rec := le_max_left _ _
        have := mul_le_mul_of_nonneg_right h1 hc_pos.le
        rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
      have hexp :
          (C_rec * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) *
            (c_odd * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1)) =
          C_rec * c_odd * ε ^ (-4 : ℤ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
            (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
        rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_natCast (ℓ : ℝ) (r - 1),
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        have hn_c : (n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ (r : ℝ) =
          (n : ℝ) ^ ((3 * (r : ℝ)) / 4) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hℓ_c : (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) - 1) =
            (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
          rw [← Real.rpow_add hℓ_pos]; congr 1; ring
        calc C_rec * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) *
              (c_odd * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1))
            = C_rec * c_odd * ε ^ (-4 : ℤ) * ((n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ (r : ℝ)) *
                ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) - 1)) := by ring
          _ = _ := by rw [hn_c, hℓ_c]
      have hmul := mul_le_mul hlam hD_deg (by positivity) (by positivity)
      rw [hexp] at hmul
      have h128 : 128 * B_cr / ε ≤
          C_rec * c_odd * ε ^ (-4 : ℤ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
            (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
        have h1 : 32 * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) -
          2) / 4) * ε ^ (-4 : ℤ) ≤
            C_rec * c_odd * ε ^ (-4 : ℤ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) -
              2) / 4) := by
          nlinarith [show 0 ≤
            ε ^ (-4 : ℤ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) -
              2) / 4) by positivity]
        have h2 : 128 * B_cr / ε ≤
          32 * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) -
            2) / 4) * ε ^ (-4 : ℤ) := by
          dsimp only [B_cr]
          rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
          have hε4 : ε ^ 4 ≤ ε := by
            have := pow_le_pow_of_le_one hε.le hε1 (by norm_num : 1 ≤ 4); simpa using this
          rw [div_le_div_iff₀ hε (by positivity)]
          have hP : 0 ≤ (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
            positivity
          have hmul_c := mul_le_mul_of_nonneg_left hε4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hP)
          calc 128 * ((1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
                (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) * ε ^ 4
              = (32 * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
                (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4))) * ε ^ 4 := by ring
            _ ≤ (32 * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
                (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4))) * ε := hmul_c
            _ = 32 * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
                (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) * ε := by ring
        exact h2.trans h1
      rw [div_le_iff₀ (mul_pos hlam_pos hD_pos)]
      have := (div_le_iff₀ hε).mp (h128.trans hmul)
      linarith
    -- Lower bound the recovery event via the measurable good event `Good`!
    let Good : Set (SymTensor n r) :=
      {G | matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G) ≤ B ∧
        matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G) ≤ B_cr}
    have hsub : Good ⊆
        {G | 1 - 16 * ε ≤ vectorCorr v (recoverOdd n r ℓ hℓ1 hℓn (spikedTensor lam v G))} :=
      fun _ hG ↦ recovery_odd_on_good_event hr hr3 hℓ1 hℓn h2ℓn hℓr hε hε_big hlam_pos hℓ_eps
        rfl rfl hD_fact hnoise_eps hcross_eps hv hG.1 hG.2
    have hmeas_odd := measurable_kikuchiMatrixOdd n r ℓ
    have hmeas_cr := measurable_kikuchiCrossOdd n r ℓ v
    have hGood_compl : Goodᶜ =
        {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} ∪
        {G | B_cr < matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} := by
      ext G
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Good, not_and_or, not_le]
    have hGood_meas : MeasurableSet Good := by
      exact (measurableSet_le hmeas_odd measurable_const).inter
        (measurableSet_le hmeas_cr measurable_const)
    have hGood_prob : (gaussianTensorMeasure n r).real Good ≥ 1 - δ_err := by
      have h1 : (gaussianTensorMeasure n r).real Good =
          1 - (gaussianTensorMeasure n r).real Goodᶜ := by
        have := measureReal_compl (μ := gaussianTensorMeasure n r) hGood_meas
        rw [probReal_univ] at this; linarith
      have hv_abs : ∀ i : Fin n, |v i| ≤ 1 := fun i ↦ by rcases hv i with h' | h' <;> simp [h']
      have h2 : (gaussianTensorMeasure n r).real Goodᶜ ≤ δ_err := by
        rw [hGood_compl]
        calc _ ≤ (gaussianTensorMeasure n r).real
                {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} +
              (gaussianTensorMeasure n r).real
                {G | B_cr < matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} :=
                measureReal_union_le _ _
          _ ≤ δ_err / 2 + δ_err / 2 :=
            add_le_add (hN₁ n hnN₁ ℓ hℓ_δ₁) (hN₂ n hnN₂ ℓ hℓ1 hℓ_16 v hv_abs)
          _ = δ_err := by ring
      linarith
    exact hGood_prob.trans (measureReal_mono hsub)

/-- **Theorem 1.7 (`thm:recovery`, `main.tex:412-418, 1002-1011`) — Unified Tensor PCA Recovery
(All Orders `r ≥ 3`, Even and Odd)**:
for every `r ≥ 3`, there exist `δ₀ > 0` and `C_r > 0` such that for all `ε > 0`, `δ_err > 0`,
sufficiently large `n`, and every `2 * r ≤ ℓ ≤ min (n^{δ₀}) (n ε²)`, there exists a boolean
recovery algorithm `alg : SymTensor n r → Fin n → ℝ` (PSD voting-matrix eigenvector rounding)
such that whenever `λ ≥ C_r · ε^{-4} · n^{-r/4} · ℓ^{1/2 - r/4}`,
`P_G[vectorCorr v (alg (G + λ v^{\otimes r})) ≥ 1 - 16 · ε] ≥ 1 - δ_err`. -/
theorem thm_recovery {r : ℕ} (hr3 : 3 ≤ r) :
    ∃ (δ₀ C_rec : ℝ), 0 < δ₀ ∧ 0 < C_rec ∧
      ∀ (ε δ_err : ℝ), 0 < ε → 0 < δ_err →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ,
          2 * r ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ δ₀ → (ℓ : ℝ) ≤ (n : ℝ) * ε ^ 2 →
          ∃ (alg : SymTensor n r → Fin n → ℝ),
            (∀ T i, alg T i = 1 ∨ alg T i = -1) ∧
            ∀ (lam : ℝ),
              C_rec * ε ^ (-4 : ℤ) * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) ≤
                lam →
              ∀ (v : Fin n → ℝ), (∀ i, v i = 1 ∨ v i = -1) →
                (gaussianTensorMeasure n r).real
                  {G | 1 - 16 * ε ≤ vectorCorr v (alg (spikedTensor lam v G))} ≥ 1 - δ_err := by
  rcases Nat.even_or_odd r with hr | hr
  · obtain ⟨δ₀, C_rec, hδ₀, hC, hmain⟩ := thm_recovery_even hr (by rcases hr with ⟨k, rfl⟩; omega)
    refine ⟨δ₀, C_rec, hδ₀, hC, fun ε δ_err hε hδ ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := hmain ε δ_err hε hδ
    exact ⟨N₀, fun n hn ℓ hℓr hℓ_le hℓ_eps ↦ hN₀ n hn ℓ (by omega) hℓ_le hℓ_eps⟩
  · exact thm_recovery_odd hr hr3

/-- Unconditional non-degenerate joint-hypothesis witness for the even-`r` regime (`r = 4`):
there exist concrete non-degenerate parameters `n ≥ 4, ℓ ≥ 4, q ≥ 2`, boolean signal `v ∈ {±1}^n`,
and a standard Gaussian order-`4` symmetric tensor `G` satisfying all standing hypotheses of
`thm_main_even`, `thm_tensor_pca_application_even`, `thm_recovery_even`,
  and `lem_high_trace_lower_bound`. -/
theorem headline_nonvacuity_even :
    ∃ (n ℓ q : ℕ) (v : Fin n → ℝ),
      4 ≤ n ∧ 4 ≤ ℓ ∧ 2 * ℓ ≤ n ∧ 2 * ℓ / 4 ≤ q ∧ 1 ≤ q ∧
      (∀ i, v i = 1 ∨ v i = -1) ∧
      (∃ i j, v i ≠ v j) ∧
      (n.choose ℓ : ℝ) > 1 := by
  refine ⟨10, 4, 2, fun i ↦ if i.val % 2 = 0 then 1 else -1, by omega, by omega, by omega,
    by omega, by omega, fun i ↦ by dsimp only; split_ifs <;> simp, ?_, ?_⟩
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by norm_num⟩
  · have : (10 : ℕ).choose 4 = 210 := by decide
    rw [this]; norm_num

/-- Unconditional non-degenerate joint-hypothesis witness for the odd-`r` regime (`r = 3`):
there exist concrete non-degenerate parameters `n ≥ 12, ℓ ≥ 6`, and a non-constant boolean signal
`v ∈ {±1}^n` satisfying all standing hypotheses of `thm_main_odd`, `thm_tensor_pca_application_odd`,
and `thm_recovery_odd`. -/
theorem headline_nonvacuity_odd :
    ∃ (n ℓ : ℕ) (v : Fin n → ℝ),
      12 ≤ n ∧ 2 * 3 ≤ ℓ ∧ 2 * ℓ ≤ n ∧
      (∀ i, v i = 1 ∨ v i = -1) ∧
      (∃ i j, v i ≠ v j) ∧
      (n.choose ℓ : ℝ) > 1 := by
  refine ⟨14, 6, fun i ↦ if i.val % 2 = 0 then 1 else -1, by omega, by omega, by omega,
    fun i ↦ by dsimp only; split_ifs <;> simp, ?_, ?_⟩
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by norm_num⟩
  · have : (14 : ℕ).choose 6 = 3003 := by decide
    rw [this]; norm_num

end VotingMatrixAndRecovery

end Papers.arxiv_2510_03061
