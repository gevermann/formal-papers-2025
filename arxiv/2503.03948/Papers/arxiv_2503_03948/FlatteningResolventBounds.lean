module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.FlatteningSymmetry
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow

/-!
# Resolvent Commutator Bounds for Spectral Flattening

This module formalizes the weighted resolvent integral estimates and operator-norm bounds on
$A_0 [Q^{-s}, M]$ for $M \in \{X, Y, H\}$ from Supplementary Section SI.F (Eqs. L1123–L1135) of
Lee, Wong, Vaidya, Loring, and Cerjan, *Classification of Fragile Topology Enabled by Matrix
Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Eqs. (L1123–L1135): `l2_opNorm_inv_sqrt_mul_le_one`, `l2_opNorm_rpow_le_of_smul_one_le`,
  `l2_opNorm_mul_rpow_neg_commutator_le`, `l2_opNorm_inv_add_smul_one_mul_pair_le`,
  `component_sq_le_quadraticOperator`, `l2_opNorm_mul_rpow_neg_commutator_X_le`,
  `l2_opNorm_mul_rpow_neg_commutator_Y_le`, `l2_opNorm_mul_rpow_neg_commutator_H_le`.
-/

namespace Papers.arxiv_2503_03948

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

public section

/-! ### Weighted resolvent commutator bounds for $Q^{-s}$ -/

/-- If $A$ is Hermitian and $A^2 \le Q$ with $Q$ positive semidefinite, then
$\lVert A (Q + u I)^{-1/2} \rVert \le 1$ and $\lVert (Q + u I)^{-1/2} A \rVert \le 1$
for every $u > 0$. -/
theorem l2_opNorm_inv_sqrt_mul_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {Q A : Matrix n n ℂ} (hQ : Q.PosSemidef) (hA : A.IsHermitian) (hAQ : A * A ≤ Q)
    {u : ℝ} (hu : 0 < u) :
    let B := (Q + (u : ℂ) • 1) ^ (-1 / 2 : ℝ)
    ‖A * B‖ ≤ 1 ∧ ‖B * A‖ ≤ 1 := by
  intro B
  have hQu_pos : (Q + (u : ℂ) • 1).PosDef := by
    refine Matrix.PosDef.posSemidef_add hQ (Matrix.PosDef.one.smul ?_)
    rw [RCLike.pos_iff]
    exact ⟨hu, rfl⟩
  have hB_herm : B.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp
      (CFC.rpow_nonneg : 0 ≤ (Q + (u : ℂ) • 1) ^ (-1 / 2 : ℝ))).isHermitian
  have hBB : B * B = (Q + (u : ℂ) • 1)⁻¹ := by
    dsimp only [B]
    rw [← CFC.rpow_add hQu_pos.isUnit]
    have hhalf : (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 := by norm_num
    rw [hhalf, ← CFC.inverse_eq_rpow_neg_one
      (Matrix.isStrictlyPositive_iff_posDef.mpr hQu_pos), ← Matrix.nonsing_inv_eq_ringInverse]
  have hB_unit : IsUnit B := by
    rw [isUnit_iff_exists_inv]
    refine ⟨(Q + (u : ℂ) • 1) ^ (1 / 2 : ℝ), ?_⟩
    dsimp only [B]
    rw [← CFC.rpow_add hQu_pos.isUnit, show (-1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 by norm_num,
      CFC.rpow_zero _ hQu_pos.posSemidef.nonneg]
  have hBAB_le : B * (A * A) * B ≤ 1 := by
    have h1 : B * (A * A) * B ≤ B * Q * B := by
      rw [Matrix.le_iff]
      have heq : B * Q * B - B * (A * A) * B = Bᴴ * (Q - A * A) * B := by
        rw [hB_herm.eq]
        simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      exact (Matrix.le_iff.mp hAQ).conjTranspose_mul_mul_same B
    have h2 : B * Q * B ≤ B * (Q + (u : ℂ) • 1) * B := by
      rw [Matrix.le_iff]
      have hQ_le : Q ≤ Q + (u : ℂ) • 1 := by
        rw [Matrix.le_iff, add_sub_cancel_left]
        refine Matrix.PosSemidef.one.smul ?_
        rw [RCLike.nonneg_iff]
        exact ⟨hu.le, rfl⟩
      have heq : B * (Q + (u : ℂ) • 1) * B - B * Q * B = Bᴴ * (Q + (u : ℂ) • 1 - Q) * B := by
        rw [hB_herm.eq]
        simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      exact (Matrix.le_iff.mp hQ_le).conjTranspose_mul_mul_same B
    have h3 : B * (Q + (u : ℂ) • 1) * B = 1 := by
      calc
        B * (Q + (u : ℂ) • 1) * B
            = (Q + (u : ℂ) • 1) ^ (-1 / 2 : ℝ) * (Q + (u : ℂ) • 1) ^ (1 : ℝ) *
                (Q + (u : ℂ) • 1) ^ (-1 / 2 : ℝ) := by
              rw [CFC.rpow_one _ hQu_pos.posSemidef.nonneg]
        _ = (Q + (u : ℂ) • 1) ^ ((-1 / 2 : ℝ) + 1 + (-1 / 2 : ℝ)) := by
              rw [← CFC.rpow_add hQu_pos.isUnit, ← CFC.rpow_add hQu_pos.isUnit]
        _ = 1 := by
              rw [show (-1 / 2 : ℝ) + 1 + (-1 / 2 : ℝ) = 0 by norm_num,
                CFC.rpow_zero _ hQu_pos.posSemidef.nonneg]
    exact (h1.trans h2).trans h3.le
  have hBAB_psd : (B * (A * A) * B).PosSemidef := by
    have heq : B * (A * A) * B = (A * B)ᴴ * (A * B) := by
      rw [Matrix.conjTranspose_mul, hA.eq, hB_herm.eq]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self (A * B)
  have hBAB_norm : ‖B * (A * A) * B‖ ≤ 1 := by
    rw [hBAB_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hBAB_psd.eigenvalues_nonneg i)]
    exact (isHermitian_le_smul_one_iff hBAB_psd.isHermitian 1).mp
      (by rwa [Complex.ofReal_one, one_smul]) i
  have hAB_norm : ‖A * B‖ ≤ 1 := by
    have hsq : ‖A * B‖ ^ 2 ≤ 1 ^ 2 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self (A * B)]
      have heq : (A * B)ᴴ * (A * B) = B * (A * A) * B := by
        rw [Matrix.conjTranspose_mul, hA.eq, hB_herm.eq]
        simp only [Matrix.mul_assoc]
      rw [heq, one_pow]
      exact hBAB_norm
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hBA_norm : ‖B * A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose (B * A), Matrix.conjTranspose_mul, hA.eq, hB_herm.eq]
    exact hAB_norm
  exact ⟨hAB_norm, hBA_norm⟩

/-- If $Q$ is positive definite with $c I \le Q$ ($c > 0$) and $s \le 0$, then
$\lVert Q^s \rVert \le c^s$. -/
theorem l2_opNorm_rpow_le_of_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c)
    (hlow : ((c : ℝ) : ℂ) • 1 ≤ Q) {s : ℝ} (hs : s ≤ 0) :
    ‖Q ^ s‖ ≤ c ^ s := by
  have heig := (isHermitian_smul_one_le_iff hQ.isHermitian c).mp hlow
  rw [CFC.rpow_eq_cfc_real hQ.posSemidef.nonneg]
  refine norm_cfc_le (Real.rpow_nonneg hc.le s) fun x hx ↦ ?_
  rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hi_pos : 0 < hQ.isHermitian.eigenvalues i := lt_of_lt_of_le hc (heig i)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hi_pos.le s)]
  exact Real.rpow_le_rpow_of_nonpos hc (heig i) hs

/-- Weighted resolvent commutator integration lemma: a pointwise bound
$\lVert A_0 (Q + u I)^{-1} [M, Q] (Q + u I)^{-1} \rVert \le (u + c)^{-1} K$ for $u > 0$
yields $\lVert A_0 [Q^{-s}, M] \rVert \le c^{-s} K$ for $0 \le s < 1$. -/
theorem l2_opNorm_mul_rpow_neg_commutator_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c)
    (A₀ M : Matrix n n ℂ) {s K : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hK : 0 ≤ K)
    (hbound : ∀ u : ℝ, 0 < u →
      ‖A₀ * ((Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M) * (Q + (u : ℂ) • 1)⁻¹)‖ ≤
        (u + c)⁻¹ * K) :
    ‖A₀ * (Q ^ (-s) * M - M * Q ^ (-s))‖ ≤ c ^ (-s) * K := by
  by_cases hs : s = 0
  · subst hs
    simp only [neg_zero, CFC.rpow_zero _ hQ.posSemidef.nonneg, Matrix.mul_one,
      sub_self, Matrix.mul_zero, norm_zero, Real.rpow_zero, one_mul]
    exact hK
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    obtain ⟨hint, hQ_int⟩ := rpow_neg_eq_integral_resolvent hQ hs_pos hs1
    let T : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      LinearMap.mkContinuous
        { toFun := fun A ↦ A₀ * (A * M - M * A)
          map_add' := fun A B ↦ by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub]; abel
          map_smul' := fun r A ↦ by
            change A₀ * (((r : ℂ) • A) * M - M * ((r : ℂ) • A)) =
              (r : ℂ) • (A₀ * (A * M - M * A))
            simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub] }
        (‖A₀‖ * (2 * ‖M‖))
        (fun A ↦ by
          calc
            ‖A₀ * (A * M - M * A)‖ ≤ ‖A₀‖ * ‖A * M - M * A‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ ‖A₀‖ * (‖A * M‖ + ‖M * A‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
            _ ≤ ‖A₀‖ * (‖A‖ * ‖M‖ + ‖M‖ * ‖A‖) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
                (norm_nonneg _)
            _ = (‖A₀‖ * (2 * ‖M‖)) * ‖A‖ := by ring)
    have hT_eq : A₀ * (Q ^ (-s) * M - M * Q ^ (-s)) =
        (Real.sin (Real.pi * s) / Real.pi : ℝ) •
          ∫ u in Set.Ioi (0 : ℝ),
            T (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) := by
      change T (Q ^ (-s)) = _
      rw [hQ_int]
      have hsmul_real : ((Real.sin (Real.pi * s) / Real.pi : ℝ) : ℂ) •
            ∫ u in Set.Ioi (0 : ℝ), ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹ =
          (Real.sin (Real.pi * s) / Real.pi : ℝ) •
            ∫ u in Set.Ioi (0 : ℝ), ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹ := rfl
      rw [hsmul_real, T.map_smul, ← T.integral_comp_comm hint]
    have hsin_pos : 0 < Real.sin (Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs_pos)
        ((mul_lt_iff_lt_one_right Real.pi_pos).mpr hs1)
    have hcoef_nonneg : 0 ≤ Real.sin (Real.pi * s) / Real.pi :=
      div_nonneg hsin_pos.le Real.pi_pos.le
    have hint_g : MeasureTheory.IntegrableOn
        (fun u : ℝ ↦ K * (u ^ (-s) / (u + c))) (Set.Ioi 0) :=
      (rpow_neg_inv_add_integral hs_pos hs1 hc).1.const_mul K
    have hnorm_ae : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ‖T (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹)‖ ≤ K * (u ^ (-s) / (u + c)) := by
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have hTu : T (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) =
          (u ^ (-s) : ℝ) •
            (A₀ * ((Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M) * (Q + (u : ℂ) • 1)⁻¹)) := by
        change A₀ * ((((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) * M -
            M * (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹)) = _
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.mul_smul,
          commutator_resolvent_eq hQ M hu.le]
        rfl
      rw [hTu, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu.le (-s))]
      calc
        u ^ (-s) * ‖A₀ * ((Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M) * (Q + (u : ℂ) • 1)⁻¹)‖
            ≤ u ^ (-s) * ((u + c)⁻¹ * K) :=
              mul_le_mul_of_nonneg_left (hbound u hu) (Real.rpow_nonneg hu.le _)
        _ = K * (u ^ (-s) / (u + c)) := by rw [div_eq_mul_inv]; ring
    have hint_norm := MeasureTheory.norm_integral_le_of_norm_le hint_g hnorm_ae
    calc
      ‖A₀ * (Q ^ (-s) * M - M * Q ^ (-s))‖
          = (Real.sin (Real.pi * s) / Real.pi) *
              ‖∫ u in Set.Ioi (0 : ℝ),
                T (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹)‖ := by
            rw [hT_eq, norm_smul, Real.norm_of_nonneg hcoef_nonneg]
      _ ≤ (Real.sin (Real.pi * s) / Real.pi) *
            ∫ u in Set.Ioi (0 : ℝ), K * (u ^ (-s) / (u + c)) :=
            mul_le_mul_of_nonneg_left hint_norm hcoef_nonneg
      _ = K * ((Real.sin (Real.pi * s) / Real.pi) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (-s) / (u + c)) := by
            rw [MeasureTheory.integral_const_mul]; ring
      _ = c ^ (-s) * K := by
            rw [(rpow_neg_inv_add_integral hs_pos hs1 hc).2]; ring

/-- Resolvent-pair norm bound for $A_0 (Q + u I)^{-1} (A C + C A) (Q + u I)^{-1}$ when
$A_0^2, A^2 \le Q$ and $c I \le Q$. -/
theorem l2_opNorm_inv_add_smul_one_mul_pair_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q A₀ A C : Matrix n n ℂ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c)
    (hlow : ((c : ℝ) : ℂ) • 1 ≤ Q) (hA₀ : A₀.IsHermitian) (hA : A.IsHermitian)
    (hA₀Q : A₀ * A₀ ≤ Q) (hAQ : A * A ≤ Q) {u : ℝ} (hu : 0 < u) :
    ‖A₀ * ((Q + (u : ℂ) • 1)⁻¹ * (A * C + C * A) * (Q + (u : ℂ) • 1)⁻¹)‖ ≤
      (u + c)⁻¹ * (2 * ‖C‖) := by
  have heig := (isHermitian_smul_one_le_iff hQ.isHermitian c).mp hlow
  let B := (Q + (u : ℂ) • 1) ^ (-1 / 2 : ℝ)
  have hQu_pos : (Q + (u : ℂ) • 1).PosDef := by
    refine hQ.add_posSemidef (Matrix.PosSemidef.one.smul ?_)
    rw [RCLike.nonneg_iff]
    exact ⟨hu.le, rfl⟩
  have hBB : B * B = (Q + (u : ℂ) • 1)⁻¹ := by
    dsimp only [B]
    rw [← CFC.rpow_add hQu_pos.isUnit]
    have hhalf : (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 := by norm_num
    rw [hhalf, ← CFC.inverse_eq_rpow_neg_one
      (Matrix.isStrictlyPositive_iff_posDef.mpr hQu_pos), ← Matrix.nonsing_inv_eq_ringInverse]
  obtain ⟨hA₀B, _⟩ := l2_opNorm_inv_sqrt_mul_le_one hQ.posSemidef hA₀ hA₀Q hu
  obtain ⟨hAB, hBA⟩ := l2_opNorm_inv_sqrt_mul_le_one hQ.posSemidef hA hAQ hu
  have hQu_low : ((u + c : ℝ) : ℂ) • 1 ≤ Q + (u : ℂ) • 1 := by
    rw [Matrix.le_iff]
    have heq : Q + (u : ℂ) • 1 - ((u + c : ℝ) : ℂ) • 1 = Q - ((c : ℝ) : ℂ) • 1 := by
      simp only [Complex.ofReal_add, add_smul]; abel
    rw [heq]
    exact Matrix.le_iff.mp hlow
  have hB_norm : ‖B‖ ≤ (u + c) ^ (-1 / 2 : ℝ) :=
    l2_opNorm_rpow_le_of_smul_one_le hQu_pos (by linarith) hQu_low (by norm_num)
  have hR_norm : ‖(Q + (u : ℂ) • 1)⁻¹‖ ≤ (u + c)⁻¹ :=
    l2_opNorm_inv_add_smul_one_le hQ hc heig hu.le
  have hsplit : A₀ * ((Q + (u : ℂ) • 1)⁻¹ * (A * C + C * A) * (Q + (u : ℂ) • 1)⁻¹) =
      (A₀ * B) * (B * A) * C * (Q + (u : ℂ) • 1)⁻¹ +
        (A₀ * B) * B * C * (A * B) * B := by
    simp only [Matrix.mul_add, Matrix.add_mul, ← hBB, Matrix.mul_assoc]
  have hB_sq : (u + c) ^ (-1 / 2 : ℝ) * (u + c) ^ (-1 / 2 : ℝ) = (u + c)⁻¹ := by
    rw [← Real.rpow_add (by linarith)]
    norm_num [Real.rpow_neg_one]
  have ht1 : ‖(A₀ * B) * (B * A) * C * (Q + (u : ℂ) • 1)⁻¹‖ ≤ (u + c)⁻¹ * ‖C‖ := by
    calc
      ‖(A₀ * B) * (B * A) * C * (Q + (u : ℂ) • 1)⁻¹‖
          ≤ ‖A₀ * B‖ * ‖B * A‖ * ‖C‖ * ‖(Q + (u : ℂ) • 1)⁻¹‖ := by
            have h1 := Matrix.l2_opNorm_mul ((A₀ * B) * (B * A) * C) (Q + (u : ℂ) • 1)⁻¹
            have h2 := Matrix.l2_opNorm_mul ((A₀ * B) * (B * A)) C
            have h3 := Matrix.l2_opNorm_mul (A₀ * B) (B * A)
            have h2' := mul_le_mul_of_nonneg_right h2 (norm_nonneg (Q + (u : ℂ) • 1)⁻¹)
            have h3' := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h3 (norm_nonneg C))
              (norm_nonneg (Q + (u : ℂ) • 1)⁻¹)
            exact h1.trans (h2'.trans h3')
      _ ≤ 1 * 1 * ‖C‖ * (u + c)⁻¹ := by
            refine mul_le_mul (mul_le_mul (mul_le_mul hA₀B hBA (norm_nonneg _) zero_le_one)
              le_rfl (norm_nonneg _) (by positivity)) hR_norm (norm_nonneg _) (by positivity)
      _ = (u + c)⁻¹ * ‖C‖ := by ring
  have ht2 : ‖(A₀ * B) * B * C * (A * B) * B‖ ≤ (u + c)⁻¹ * ‖C‖ := by
    calc
      ‖(A₀ * B) * B * C * (A * B) * B‖
          ≤ ‖A₀ * B‖ * ‖B‖ * ‖C‖ * ‖A * B‖ * ‖B‖ := by
            have h1 := Matrix.l2_opNorm_mul ((A₀ * B) * B * C * (A * B)) B
            have h2 := Matrix.l2_opNorm_mul ((A₀ * B) * B * C) (A * B)
            have h3 := Matrix.l2_opNorm_mul ((A₀ * B) * B) C
            have h4 := Matrix.l2_opNorm_mul (A₀ * B) B
            have h3' := mul_le_mul_of_nonneg_right h3 (norm_nonneg (A * B))
            have h4' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (norm_nonneg C))
              (norm_nonneg (A * B))
            have h12 : ‖(A₀ * B) * B * C * (A * B) * B‖ ≤
                ‖A₀ * B‖ * ‖B‖ * ‖C‖ * ‖A * B‖ * ‖B‖ := by
              calc
                ‖(A₀ * B) * B * C * (A * B) * B‖
                    ≤ ‖(A₀ * B) * B * C * (A * B)‖ * ‖B‖ := h1
                _ ≤ (‖(A₀ * B) * B * C‖ * ‖A * B‖) * ‖B‖ :=
                    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
                _ ≤ ((‖(A₀ * B) * B‖ * ‖C‖) * ‖A * B‖) * ‖B‖ :=
                    mul_le_mul_of_nonneg_right h3' (norm_nonneg _)
                _ ≤ (((‖A₀ * B‖ * ‖B‖) * ‖C‖) * ‖A * B‖) * ‖B‖ :=
                    mul_le_mul_of_nonneg_right h4' (norm_nonneg _)
                _ = ‖A₀ * B‖ * ‖B‖ * ‖C‖ * ‖A * B‖ * ‖B‖ := by ring
            exact h12
      _ ≤ 1 * (u + c) ^ (-1 / 2 : ℝ) * ‖C‖ * 1 * (u + c) ^ (-1 / 2 : ℝ) := by
            have hr1 : ‖A₀ * B‖ * ‖B‖ ≤ 1 * (u + c) ^ (-1 / 2 : ℝ) :=
              mul_le_mul hA₀B hB_norm (norm_nonneg _) zero_le_one
            have hr2 : ‖A₀ * B‖ * ‖B‖ * ‖C‖ ≤ 1 * (u + c) ^ (-1 / 2 : ℝ) * ‖C‖ :=
              mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
            have hr3 : ‖A₀ * B‖ * ‖B‖ * ‖C‖ * ‖A * B‖ ≤
                1 * (u + c) ^ (-1 / 2 : ℝ) * ‖C‖ * 1 :=
              mul_le_mul hr2 hAB (norm_nonneg _) (by positivity)
            exact mul_le_mul hr3 hB_norm (norm_nonneg _) (by positivity)
      _ = ((u + c) ^ (-1 / 2 : ℝ) * (u + c) ^ (-1 / 2 : ℝ)) * ‖C‖ := by ring
      _ = (u + c)⁻¹ * ‖C‖ := by rw [hB_sq]
  rw [hsplit]
  calc
    ‖(A₀ * B) * (B * A) * C * (Q + (u : ℂ) • 1)⁻¹ + (A₀ * B) * B * C * (A * B) * B‖
        ≤ ‖(A₀ * B) * (B * A) * C * (Q + (u : ℂ) • 1)⁻¹‖ +
            ‖(A₀ * B) * B * C * (A * B) * B‖ := norm_add_le _ _
    _ ≤ (u + c)⁻¹ * ‖C‖ + (u + c)⁻¹ * ‖C‖ := add_le_add ht1 ht2
    _ = (u + c)⁻¹ * (2 * ‖C‖) := by ring

/-- For Hermitian matrices $X, Y, H$, each component square $X^2, Y^2, H^2$ is bounded above
by $Q(X, Y, H)$ in Loewner order. -/
theorem component_sq_le_quadraticOperator {n : Type*} [Fintype n]
    {X Y H : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian) :
    X * X ≤ quadraticOperator X Y H ∧
      Y * Y ≤ quadraticOperator X Y H ∧
      H * H ≤ quadraticOperator X Y H := by
  have hXX := posSemidef_mul_self_of_isHermitian hX
  have hYY := posSemidef_mul_self_of_isHermitian hY
  have hHH := posSemidef_mul_self_of_isHermitian hH
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.le_iff, quadraticOperator_def]
    have heq : X * X + Y * Y + H * H - X * X = Y * Y + H * H := by abel
    rw [heq]; exact hYY.add hHH
  · rw [Matrix.le_iff, quadraticOperator_def]
    have heq : X * X + Y * Y + H * H - Y * Y = X * X + H * H := by abel
    rw [heq]; exact hXX.add hHH
  · rw [Matrix.le_iff, quadraticOperator_def]
    have heq : X * X + Y * Y + H * H - H * H = X * X + Y * Y := by abel
    rw [heq]; exact hXX.add hYY

/-- Weighted commutator estimate $\lVert A_0 [Q^{-s}, X] \rVert \le 2 c^{-s} \epsilon$ when
$A_0^2 \le Q$, $c I \le Q$, $[X, Y] = 0$, and $\lVert [H, X] \rVert \le \epsilon$. -/
theorem l2_opNorm_mul_rpow_neg_commutator_X_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H A₀ : Matrix n n ℂ} {c ε s : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (hA₀ : A₀.IsHermitian) (hA₀Q : A₀ * A₀ ≤ quadraticOperator X Y H)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ‖A₀ * ((quadraticOperator X Y H) ^ (-s) * X - X * (quadraticOperator X Y H) ^ (-s))‖ ≤
      2 * c ^ (-s) * ε := by
  have hQ := quadraticOperator_posDef_of_loewner_bound hX hY hH hc hlow
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  obtain ⟨_, _, hHHQ⟩ := component_sq_le_quadraticOperator hX hY hH
  have hbound : ∀ u : ℝ, 0 < u →
      ‖A₀ * ((quadraticOperator X Y H + (u : ℂ) • 1)⁻¹ *
        (X * quadraticOperator X Y H - quadraticOperator X Y H * X) *
        (quadraticOperator X Y H + (u : ℂ) • 1)⁻¹)‖ ≤
        (u + c)⁻¹ * (2 * ε) := by
    intro u hu
    have hcomm : X * quadraticOperator X Y H - quadraticOperator X Y H * X =
        -(H * (H * X - X * H) + (H * X - X * H) * H) := by
      have hcomm0 : Y * X - X * Y = 0 := sub_eq_zero.mpr hXY.symm.eq
      have h1 := quadraticOperator_commutator_X X Y H
      rw [hcomm0, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h1
      rw [← neg_sub (quadraticOperator X Y H * X), h1]
    have hcomm2 : X * quadraticOperator X Y H - quadraticOperator X Y H * X =
        H * (-(H * X - X * H)) + (-(H * X - X * H)) * H := by
      rw [hcomm, Matrix.mul_neg, Matrix.neg_mul, neg_add]
    rw [hcomm2]
    have hstep := l2_opNorm_inv_add_smul_one_mul_pair_le hQ hc hlow hA₀ hH hA₀Q hHHQ hu
      (C := -(H * X - X * H))
    rw [norm_neg] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith)))
  have hres := l2_opNorm_mul_rpow_neg_commutator_le hQ hc A₀ X hs0 hs1
    (by linarith) hbound
  linarith

/-- Weighted commutator estimate $\lVert A_0 [Q^{-s}, Y] \rVert \le 2 c^{-s} \epsilon$ when
$A_0^2 \le Q$, $c I \le Q$, $[X, Y] = 0$, and $\lVert [H, Y] \rVert \le \epsilon$. -/
theorem l2_opNorm_mul_rpow_neg_commutator_Y_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H A₀ : Matrix n n ℂ} {c ε s : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (hA₀ : A₀.IsHermitian) (hA₀Q : A₀ * A₀ ≤ quadraticOperator X Y H)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ‖A₀ * ((quadraticOperator X Y H) ^ (-s) * Y - Y * (quadraticOperator X Y H) ^ (-s))‖ ≤
      2 * c ^ (-s) * ε := by
  have hQ := quadraticOperator_posDef_of_loewner_bound hX hY hH hc hlow
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHY
  obtain ⟨_, _, hHHQ⟩ := component_sq_le_quadraticOperator hX hY hH
  have hbound : ∀ u : ℝ, 0 < u →
      ‖A₀ * ((quadraticOperator X Y H + (u : ℂ) • 1)⁻¹ *
        (Y * quadraticOperator X Y H - quadraticOperator X Y H * Y) *
        (quadraticOperator X Y H + (u : ℂ) • 1)⁻¹)‖ ≤
        (u + c)⁻¹ * (2 * ε) := by
    intro u hu
    have hcomm : Y * quadraticOperator X Y H - quadraticOperator X Y H * Y =
        H * (-(H * Y - Y * H)) + (-(H * Y - Y * H)) * H := by
      have hcomm0 : X * Y - Y * X = 0 := sub_eq_zero.mpr hXY.eq
      have h1 := quadraticOperator_commutator_Y X Y H
      rw [hcomm0, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h1
      rw [← neg_sub (quadraticOperator X Y H * Y), h1, Matrix.mul_neg, Matrix.neg_mul, neg_add]
    rw [hcomm]
    have hstep := l2_opNorm_inv_add_smul_one_mul_pair_le hQ hc hlow hA₀ hH hA₀Q hHHQ hu
      (C := -(H * Y - Y * H))
    rw [norm_neg] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith)))
  have hres := l2_opNorm_mul_rpow_neg_commutator_le hQ hc A₀ Y hs0 hs1
    (by linarith) hbound
  linarith

/-- Weighted commutator estimate $\lVert A_0 [Q^{-s}, H] \rVert \le 4 c^{-s} \epsilon$ when
$A_0^2 \le Q$, $c I \le Q$, and $\lVert [H, X] \rVert, \lVert [H, Y] \rVert \le \epsilon$. -/
theorem l2_opNorm_mul_rpow_neg_commutator_H_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H A₀ : Matrix n n ℂ} {c ε s : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (hA₀ : A₀.IsHermitian) (hA₀Q : A₀ * A₀ ≤ quadraticOperator X Y H)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ‖A₀ * ((quadraticOperator X Y H) ^ (-s) * H - H * (quadraticOperator X Y H) ^ (-s))‖ ≤
      4 * c ^ (-s) * ε := by
  have hQ := quadraticOperator_posDef_of_loewner_bound hX hY hH hc hlow
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  obtain ⟨hXXQ, hYYQ, _⟩ := component_sq_le_quadraticOperator hX hY hH
  have hbound : ∀ u : ℝ, 0 < u →
      ‖A₀ * ((quadraticOperator X Y H + (u : ℂ) • 1)⁻¹ *
        (H * quadraticOperator X Y H - quadraticOperator X Y H * H) *
        (quadraticOperator X Y H + (u : ℂ) • 1)⁻¹)‖ ≤
        (u + c)⁻¹ * (4 * ε) := by
    intro u hu
    let Q := quadraticOperator X Y H
    let R := (Q + (u : ℂ) • 1)⁻¹
    have hsplit : H * Q - Q * H =
        (X * (H * X - X * H) + (H * X - X * H) * X) +
          (Y * (H * Y - Y * H) + (H * Y - Y * H) * Y) := by
      have h1 := quadraticOperator_commutator_H X Y H
      rw [← neg_sub (Q * H), h1]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hmat_split : A₀ * (R * (H * Q - Q * H) * R) =
        A₀ * (R * (X * (H * X - X * H) + (H * X - X * H) * X) * R) +
          A₀ * (R * (Y * (H * Y - Y * H) + (H * Y - Y * H) * Y) * R) := by
      rw [hsplit]
      simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hmat_split]
    have h1 := l2_opNorm_inv_add_smul_one_mul_pair_le hQ hc hlow hA₀ hX hA₀Q hXXQ hu
      (C := H * X - X * H)
    have h2 := l2_opNorm_inv_add_smul_one_mul_pair_le hQ hc hlow hA₀ hY hA₀Q hYYQ hu
      (C := H * Y - Y * H)
    calc
      ‖A₀ * (R * (X * (H * X - X * H) + (H * X - X * H) * X) * R) +
          A₀ * (R * (Y * (H * Y - Y * H) + (H * Y - Y * H) * Y) * R)‖
          ≤ ‖A₀ * (R * (X * (H * X - X * H) + (H * X - X * H) * X) * R)‖ +
              ‖A₀ * (R * (Y * (H * Y - Y * H) + (H * Y - Y * H) * Y) * R)‖ := norm_add_le _ _
      _ ≤ (u + c)⁻¹ * (2 * ‖H * X - X * H‖) + (u + c)⁻¹ * (2 * ‖H * Y - Y * H‖) :=
            add_le_add h1 h2
      _ ≤ (u + c)⁻¹ * (2 * ε) + (u + c)⁻¹ * (2 * ε) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith)))
              (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith)))
      _ = (u + c)⁻¹ * (4 * ε) := by ring
  have hres := l2_opNorm_mul_rpow_neg_commutator_le hQ hc A₀ H hs0 hs1
    (by linarith) hbound
  linarith

end

end Papers.arxiv_2503_03948
