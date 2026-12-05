module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2505_22589.SphereFlowDerivatives

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generalized Ricci Flow Engine for Warped-Sphere Charts and Permutations

This module completes the abstract coordinate-chart verification of the generalized Ricci flow
equations for warped-sphere deformations in Sections 2.3 and 3.3 of Bychkov and Litvinov, *On dual
regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under
standard Lean axioms:

1. **Telescoping and off-diagonal cancellation on `SphereChart`**: verification of both the metric
   and Kalb-Ramond 2-form flow equations at every point of `SphereChart.regSet`, exported as
   `SphereChart.solvesGeneralizedRicciFlowAt`.
2. **Coordinate-permutation invariance**: `solvesGeneralizedRicciFlowAt_comp_perm` and
   `solvesGeneralizedRicciFlowOn_comp_perm`, establishing invariance of
   `SolvesGeneralizedRicciFlowAt` and `SolvesGeneralizedRicciFlowOn` under coordinate permutations
   `e : Equiv.Perm (Fin n)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

/-! ### 1. Sphere-Chart Generalized Ricci Flow Engine -/

private theorem sum_erase_one {n : ℕ} (mu : Fin n) (g : Fin n → ℝ) :
    (∑ rho ∈ Finset.univ.erase mu, g rho) = (∑ rho, g rho) - g mu := by
  linarith [Finset.add_sum_erase Finset.univ g (Finset.mem_univ mu)]

private theorem sum_erase_two {n : ℕ} {mu nu : Fin n} (hmn : mu ≠ nu) (g : Fin n → ℝ) :
    (∑ rho ∈ (Finset.univ.erase mu).erase nu, g rho) = (∑ rho, g rho) - g mu - g nu := by
  have h1 := Finset.add_sum_erase (Finset.univ.erase mu) g
    (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ nu⟩)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ mu)
  linarith

private theorem cot_mul_inv_cot {s : ℝ} (hsin : Real.sin s ≠ 0) (hcos : Real.cos s ≠ 0) :
    Real.cot s * (Real.cot s)⁻¹ = 1 :=
  mul_inv_cancel₀ (by rw [cot_eq_cos_div_sin]; exact div_ne_zero hcos hsin)

private theorem factor_psiNat_at {N : ℕ} {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : |κ| < 1)
    {θ : Fin N → ℝ} {k : Fin N} (hsin : ∀ j, Real.sin (θ j) ≠ 0) (m0 mChi : ℝ) :
    kNat N m0 mChi k.1 * (2 * sphereF N κ θ k - 1) *
        (1 - Real.cot (θ k) ^ 2 * (sphereF N κ θ k - 1)) =
      (2 * sphereF N κ θ k - 1) * sphereS N κ θ k * psiNat N κ θ m0 mChi k.1 := by
  have hP0 := (sinProdSq_pos k fun j _ ↦ hsin j).ne'
  rw [one_sub_cot_sq_mul_sphereF_sub_one hκ1 (hsin k), sphereS_apply, psiNat_apply, pExt_fin]
  field_simp [hκ0, hP0]

private theorem SphereChart.lt_sum_uTheta_eq_psiNat (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : |κ| < 1) {θ : Fin cfg.N → ℝ}
    (hθ : ∀ j, Real.sin (θ j) ≠ 0 ∧ Real.cos (θ j) ≠ 0) (k : Fin cfg.N) :
    ∑ a ∈ Finset.univ.filter (· < k), (dKind cfg.N scale κ θ (.theta a))⁻¹ *
        (uThetaDeriv cfg.N κ θ a a (.theta k) + uThetaKind cfg.N κ θ a (.theta k) *
          ((∑ lam, uKind cfg.N κ θ (.theta a) (cfg.kind lam)) -
            2 * vTheta cfg.N cfg.mChi κ θ a - 2 * uKind cfg.N κ θ (.theta a) (.theta a))) =
      scale⁻¹ * (-(2 * sphereF cfg.N κ θ k - 1) *
          (psiNat cfg.N κ θ cfg.m0 cfg.mChi 0 - psiNat cfg.N κ θ cfg.m0 cfg.mChi k.1) +
        8 * sphereF cfg.N κ θ k * (sphereF cfg.N κ θ k - 1) *
          ∑ a ∈ Finset.univ.filter (· < k), (sphereS cfg.N κ θ a)⁻¹ * Real.cot (θ a) ^ 2) := by
  have hterm : ∀ a ∈ Finset.univ.filter (· < k),
      (dKind cfg.N scale κ θ (.theta a))⁻¹ *
        (uThetaDeriv cfg.N κ θ a a (.theta k) + uThetaKind cfg.N κ θ a (.theta k) *
          ((∑ lam, uKind cfg.N κ θ (.theta a) (cfg.kind lam)) -
            2 * vTheta cfg.N cfg.mChi κ θ a - 2 * uKind cfg.N κ θ (.theta a) (.theta a))) =
      scale⁻¹ * (-(2 * sphereF cfg.N κ θ k - 1) *
          (psiNat cfg.N κ θ cfg.m0 cfg.mChi a.1 - psiNat cfg.N κ θ cfg.m0 cfg.mChi (a.1 + 1)) +
        8 * sphereF cfg.N κ θ k * (sphereF cfg.N κ θ k - 1) *
          ((sphereS cfg.N κ θ a)⁻¹ * Real.cot (θ a) ^ 2)) := fun a ha ↦ by
    have hak : a < k := (Finset.mem_filter.mp ha).2
    have hSa : sphereS cfg.N κ θ a ≠ 0 := right_ne_zero_of_mul
      (by simpa [dKind_apply] using dKind_ne_zero hscale hκ0 hκ1 hθ (.theta a))
    have hcot_inv := cot_mul_inv_cot (hθ a).1 (hθ a).2
    have hstep := sphere_telescope_step hκ0 hκ1 (fun j ↦ (hθ j).1) cfg.m0 cfg.mChi a
    rw [cfg.trace_sub_two_v]
    simp only [dKind_apply, uThetaDeriv_apply, uThetaKind_apply, asymm hak, hak.ne',
      ↓reduceIte, kNat_apply] at hstep ⊢
    rw [_root_.mul_inv_rev]
    linear_combination -(scale⁻¹ * (2 * sphereF cfg.N κ θ k - 1)) * hstep -
      scale⁻¹ * (sphereS cfg.N κ θ a)⁻¹ * (2 * sphereF cfg.N κ θ k - 1) *
        mNat cfg.m0 a.1 * hcot_inv
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, show Finset.univ.filter (· < k) =
      Finset.univ.filter (fun j : Fin cfg.N ↦ j.1 < k.1) by rfl,
    sum_filter_lt_telescope (psiNat cfg.N κ θ cfg.m0 cfg.mChi) k.1 (le_of_lt k.2)]

private theorem SphereChart.eventually_realD_ne_zero (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) :
    ∀ᶠ y in 𝓝 x, ∀ i, cfg.realD scale κ t y i ≠ 0 :=
  Filter.eventually_of_mem (cfg.isOpen_regSet.mem_nhds hx) fun _ hy ↦
    cfg.realD_ne_zero hscale hκ0 hκ1 hy

private theorem SphereChart.coordDeriv_diagLogHalf_eq (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) (alpha beta rho : Fin cfg.n) :
    coordDeriv alpha (diagLogHalf (cfg.realD scale κ t) beta rho) x =
      uKindDeriv cfg.N (κ t) (cfg.angles x) (cfg.kind alpha) (cfg.kind beta) (cfg.kind rho) := by
  rw [coordDeriv_apply]
  exact (cfg.hasDerivAt_diagLogHalf hscale hκ0 hκ1 hx alpha beta rho).deriv

private theorem SphereChart.metricOffDiag_theta_lt (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) {mu nu : Fin cfg.n} {a b : Fin cfg.N}
    (hm : cfg.kind mu = .theta a) (hn : cfg.kind nu = .theta b) (hab : a < b) :
    ricciTensorCoord (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y)) t x mu nu +
      (1 / 4 : ℝ) * hSquared (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realB scale κ) t x mu nu +
      covDerivCovector (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realV κ) t x mu nu +
      covDerivCovector (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realV κ) t x nu mu = 0 := by
  let θ := cfg.angles x
  have hx' := (cfg.mem_regSet_iff x).mp hx
  have hmn : mu ≠ nu := fun h ↦ hab.ne (SphereCoord.theta.inj (hm.symm.trans (h ▸ hn)))
  have hd_ev := cfg.eventually_realD_ne_zero hscale hκ0 hκ1 hx
  have hdx := hd_ev.self_of_nhds
  have hdu : ∀ a b r, coordDeriv a (diagLogHalf (cfg.realD scale κ t) b r) x =
      uKindDeriv cfg.N (κ t) θ (cfg.kind a) (cfg.kind b) (cfg.kind r) :=
    cfg.coordDeriv_diagLogHalf_eq hscale hκ0 hκ1 hx
  have hu : ∀ alpha rho, diagLogHalf (cfg.realD scale κ t) alpha rho x =
      uKind cfg.N (κ t) θ (cfg.kind alpha) (cfg.kind rho) :=
    fun alpha rho ↦ cfg.diagLogHalf_eq_uKind hscale hκ0 hκ1 hx alpha rho
  rw [ricciTensorCoord_diagonal_of_ne (cfg.realD scale κ) hd_ev hmn, hdu, hdu,
    cfg.quarter_hSquared_eq hscale hκ0 hκ1 hx, covDerivCovector_diagonal_of_ne _ _ hdx hmn,
    covDerivCovector_diagonal_of_ne _ _ hdx hmn.symm]
  simp only [hm, hn, uKindDeriv_apply, uThetaDeriv_comm_of_ne (κ t) θ hab.ne, sub_self, zero_add]
  have hcov_rew : ∀ p q : Fin cfg.n,
      coordDeriv p (fun z ↦ cfg.realD scale κ t z q) x / (2 * cfg.realD scale κ t x q) =
        uKind cfg.N (κ t) θ (cfg.kind p) (cfg.kind q) := fun p q ↦ by
    rw [← diagLogHalf_apply, hu p q]
  rw [hcov_rew nu mu, hcov_rew mu nu]
  have hdV1 : coordDeriv mu (fun y ↦ cfg.realV κ t y nu) x =
      Real.cot (θ b) * (-4 * cfg.mChi * Real.cot (θ a) * sphereF cfg.N (κ t) θ b *
        (sphereF cfg.N (κ t) θ b - 1) + 8 * Real.cot (θ a) * ∑ c ∈ Finset.univ.filter (b < ·),
          (sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1) -
            sphereF cfg.N (κ t) θ b * (sphereF cfg.N (κ t) θ b - 1))) := by
    rw [show (fun y ↦ cfg.realV κ t y nu) = fun y ↦ vTheta cfg.N cfg.mChi (κ t) (cfg.angles y) b
      by ext y; simp [hn],
      cfg.coordDeriv_angles mu (fun θ' ↦ vTheta cfg.N cfg.mChi (κ t) θ' b)]
    simp only [hm, angleDeriv_apply]; exact (hasDerivAt_vTheta_lt cfg.mChi hκ1 hab (hx' a).1).deriv
  have hdV2 : coordDeriv nu (fun y ↦ cfg.realV κ t y mu) x =
      Real.cot (θ a) * (4 * Real.cot (θ b) * sphereF cfg.N (κ t) θ b *
        (sphereF cfg.N (κ t) θ b - 1) + 8 * Real.cot (θ b) * ∑ c ∈ Finset.univ.filter (b < ·),
          sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1)) := by
    rw [show (fun y ↦ cfg.realV κ t y mu) = fun y ↦ vTheta cfg.N cfg.mChi (κ t) (cfg.angles y) a
      by ext y; simp [hm],
      cfg.coordDeriv_angles nu (fun θ' ↦ vTheta cfg.N cfg.mChi (κ t) θ' a)]
    simp only [hn, angleDeriv_apply]; exact (hasDerivAt_vTheta_gt cfg.mChi hκ1 hab (hx' b).1).deriv
  rw [hdV1, hdV2]
  set F : SphereCoord cfg.N → ℝ := fun ck ↦
    -uThetaDeriv cfg.N (κ t) θ b a ck - uThetaKind cfg.N (κ t) θ b ck *
      uThetaKind cfg.N (κ t) θ a ck +
      uThetaKind cfg.N (κ t) θ a ck * uThetaKind cfg.N (κ t) θ b (.theta a) +
      uThetaKind cfg.N (κ t) θ b ck * uThetaKind cfg.N (κ t) θ a (.theta b)
  have hsum_ric : (∑ rho ∈ (Finset.univ.erase mu).erase nu,
        (-coordDeriv nu (diagLogHalf (cfg.realD scale κ t) mu rho) x -
          diagLogHalf (cfg.realD scale κ t) nu rho x *
            diagLogHalf (cfg.realD scale κ t) mu rho x +
          diagLogHalf (cfg.realD scale κ t) mu rho x *
            diagLogHalf (cfg.realD scale κ t) nu mu x +
          diagLogHalf (cfg.realD scale κ t) nu rho x *
            diagLogHalf (cfg.realD scale κ t) mu nu x)) =
      2 * cfg.mChi * Real.cot (θ a) * Real.cot (θ b) * (sphereF cfg.N (κ t) θ b - 1) -
        4 * Real.cot (θ a) * Real.cot (θ b) * sphereF cfg.N (κ t) θ b *
          (sphereF cfg.N (κ t) θ b - 1) +
        ∑ j ∈ Finset.univ.filter (b < ·), Real.cot (θ a) * Real.cot (θ b) *
          (-16 * sphereF cfg.N (κ t) θ j * (sphereF cfg.N (κ t) θ j - 1) -
            4 * (2 * sphereF cfg.N (κ t) θ j - 1) *
              (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ b)) := by
    rw [show (∑ rho ∈ (Finset.univ.erase mu).erase nu, _) =
        ∑ rho ∈ (Finset.univ.erase mu).erase nu, F (cfg.kind rho) from
          Finset.sum_congr rfl fun rho _ ↦ by
            simp [hdu, hu, hm, hn, uKindDeriv_apply, uKind_apply, F],
      sum_erase_two hmn (fun rho ↦ F (cfg.kind rho)), cfg.sum_sphereCoord F]
    simp only [hm, hn, sum_fin_split b (fun j ↦ F (.theta j)),
      sum_fin_split b (fun j ↦ mNat cfg.m0 j.1 * F (.phi j))]
    have hlt_zero : ∀ j : Fin cfg.N, j < b → F (.theta j) = 0 ∧ F (.phi j) = 0 := fun j hjb ↦
      ⟨by simp [F, uThetaDeriv_apply, hab, asymm hab, hab.ne', uThetaKind_apply, hjb],
        by simp [F, uThetaDeriv_apply, hab, asymm hab, hab.ne', uThetaKind_apply, hjb]⟩
    have ht_lt : ∑ j ∈ Finset.univ.filter (· < b), F (.theta j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ (hlt_zero j (Finset.mem_filter.mp hj).2).1
    have hp_lt : ∑ j ∈ Finset.univ.filter (· < b), mNat cfg.m0 j.1 * F (.phi j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [(hlt_zero j (Finset.mem_filter.mp hj).2).2, mul_zero]
    have ht_gt : (∑ j ∈ Finset.univ.filter (b < ·), F (.theta j)) =
        ∑ j ∈ Finset.univ.filter (b < ·), Real.cot (θ a) * Real.cot (θ b) *
          (-8 * sphereF cfg.N (κ t) θ j * (sphereF cfg.N (κ t) θ j - 1) -
            2 * (2 * sphereF cfg.N (κ t) θ j - 1) *
              (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ b)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hbj := (Finset.mem_filter.mp hj).2; have haj := lt_trans hab hbj
        simp only [F, uThetaDeriv_apply, hab.ne', uThetaKind_apply, asymm haj, haj.ne', asymm hbj,
          hbj.ne', hab, asymm hab, ↓reduceIte]; ring
    have hp_gt : (∑ j ∈ Finset.univ.filter (b < ·), mNat cfg.m0 j.1 * F (.phi j)) =
        ∑ j ∈ Finset.univ.filter (b < ·), Real.cot (θ a) * Real.cot (θ b) *
          (-8 * sphereF cfg.N (κ t) θ j * (sphereF cfg.N (κ t) θ j - 1) -
            2 * (2 * sphereF cfg.N (κ t) θ j - 1) *
              (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ b)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hbj := (Finset.mem_filter.mp hj).2; have haj := lt_trans hab hbj
        have hm1 : mNat cfg.m0 j.1 = 1 := by
          simp [Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a.1) haj)]
        simp only [hm1, F, uThetaDeriv_apply, hab.ne', uThetaKind_apply, asymm haj, haj.ne',
          asymm hbj, hbj.ne', hab, asymm hab, ↓reduceIte]; ring
    have hmb1 : mNat cfg.m0 b.1 = 1 := by
      simp [Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a.1) hab)]
    rw [ht_lt, hp_lt, ht_gt, hp_gt, hmb1]
    simp only [F, uThetaDeriv_apply, hab.ne', hab, asymm hab, lt_irrefl, uThetaKind_apply,
      ↓reduceIte]
    have hmerge : (∑ x_1 ∈ Finset.univ.filter (b < ·),
          Real.cot (θ a) * Real.cot (θ b) *
            (-8 * sphereF cfg.N (κ t) θ x_1 * (sphereF cfg.N (κ t) θ x_1 - 1) -
              2 * (2 * sphereF cfg.N (κ t) θ x_1 - 1) *
                (sphereF cfg.N (κ t) θ x_1 - sphereF cfg.N (κ t) θ b))) +
        (∑ x_1 ∈ Finset.univ.filter (b < ·),
          Real.cot (θ a) * Real.cot (θ b) *
            (-8 * sphereF cfg.N (κ t) θ x_1 * (sphereF cfg.N (κ t) θ x_1 - 1) -
              2 * (2 * sphereF cfg.N (κ t) θ x_1 - 1) *
                (sphereF cfg.N (κ t) θ x_1 - sphereF cfg.N (κ t) θ b))) =
        ∑ j ∈ Finset.univ.filter (b < ·), Real.cot (θ a) * Real.cot (θ b) *
          (-16 * sphereF cfg.N (κ t) θ j * (sphereF cfg.N (κ t) θ j - 1) -
            4 * (2 * sphereF cfg.N (κ t) θ j - 1) *
              (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ b)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hmerge]
  rw [hsum_ric]
  simp only [hSqKind_apply, uKind_apply, uThetaKind_apply, hm, hn, hab, asymm hab, hab.ne',
    ↓reduceIte]
  have hv_mu : cfg.realV κ t x mu =
      Real.cot (θ a) * (cfg.mChi * (1 - sphereF cfg.N (κ t) θ a) +
        2 * ∑ j ∈ Finset.univ.filter (a < ·), (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ a))
      := by simp [hm, vTheta_apply, θ]
  have hv_nu : cfg.realV κ t x nu =
      Real.cot (θ b) * (cfg.mChi * (1 - sphereF cfg.N (κ t) θ b) +
        2 * ∑ j ∈ Finset.univ.filter (b < ·), (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ b))
      := by simp [hn, vTheta_apply, θ]
  rw [hv_mu, hv_nu]
  set S := Finset.univ.filter (b < ·)
  set S1 := ∑ j ∈ S, sphereF cfg.N (κ t) θ j ^ 2
  set S2 := ∑ j ∈ S, sphereF cfg.N (κ t) θ j
  have hq : ∀ (f : Fin cfg.N → ℝ) (A B C : ℝ), (∀ j ∈ S, f j =
        A * sphereF cfg.N (κ t) θ j ^ 2 + B * sphereF cfg.N (κ t) θ j + C) →
      ∑ j ∈ S, f j = A * S1 + B * S2 + C * (S.card : ℝ) := fun f A B C hf ↦ by
    simp_rw [Finset.sum_congr rfl hf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]; dsimp only [S1, S2]; ring
  rw [hq _ (-24 * Real.cot (θ a) * Real.cot (θ b))
      ((20 + 8 * sphereF cfg.N (κ t) θ b) * Real.cot (θ a) * Real.cot (θ b))
      (-4 * Real.cot (θ a) * Real.cot (θ b) * sphereF cfg.N (κ t) θ b) (fun _ _ ↦ by ring),
    hq (fun c ↦ sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1)) 1 (-1) 0
      (fun _ _ ↦ by ring),
    hq (fun c ↦ sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1) -
        sphereF cfg.N (κ t) θ b * (sphereF cfg.N (κ t) θ b - 1))
      1 (-1) (-(sphereF cfg.N (κ t) θ b * (sphereF cfg.N (κ t) θ b - 1))) (fun _ _ ↦ by ring),
    hq (fun j ↦ sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ b) 0 1
      (-sphereF cfg.N (κ t) θ b) (fun _ _ ↦ by ring)]
  ring

private theorem SphereChart.metricOffDiag_eq_zero (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) {mu nu : Fin cfg.n} (hmn : mu ≠ nu) :
    ricciTensorCoord (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y)) t x mu nu +
      (1 / 4 : ℝ) * hSquared (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realB scale κ) t x mu nu +
      covDerivCovector (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realV κ) t x mu nu +
      covDerivCovector (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realV κ) t x nu mu = 0 := by
  have hd_ev := cfg.eventually_realD_ne_zero hscale hκ0 hκ1 hx
  have hdx := hd_ev.self_of_nhds
  have hdu := cfg.coordDeriv_diagLogHalf_eq hscale hκ0 hκ1 hx
  have hu : ∀ alpha rho, diagLogHalf (cfg.realD scale κ t) alpha rho x =
      uKind cfg.N (κ t) (cfg.angles x) (cfg.kind alpha) (cfg.kind rho) :=
    fun alpha rho ↦ cfg.diagLogHalf_eq_uKind hscale hκ0 hκ1 hx alpha rho
  have hnonTheta : ∀ p q : Fin cfg.n, p ≠ q → (∀ a, cfg.kind p ≠ .theta a) →
      ricciTensorCoord (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y)) t x p q = 0 ∧
      ricciTensorCoord (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y)) t x q p = 0 ∧
      covDerivCovector (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realV κ) t x p q = 0 ∧
      covDerivCovector (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realV κ) t x q p = 0 := fun p q hpq hnp ↦ by
    have hu_p : ∀ r, diagLogHalf (cfg.realD scale κ t) p r x = 0 := fun r ↦ by
      rw [hu]; cases hk : cfg.kind p <;>
        [exact False.elim (hnp _ hk); rw [uKind_apply]; rw [uKind_apply]]
    have hdu_p1 : ∀ b r, coordDeriv p (diagLogHalf (cfg.realD scale κ t) b r) x = 0 := fun b r ↦ by
      rw [hdu]; cases hk : cfg.kind p <;>
        [exact False.elim (hnp _ hk); rw [uKindDeriv_apply]; rw [uKindDeriv_apply]]
    have hdu_p2 : ∀ a r, coordDeriv a (diagLogHalf (cfg.realD scale κ t) p r) x = 0 := fun a r ↦ by
      rw [hdu]; cases cfg.kind a <;>
        (cases hk : cfg.kind p <;>
          [exact False.elim (hnp _ hk); rw [uKindDeriv_apply]; rw [uKindDeriv_apply]])
    have hv_p : ∀ y, cfg.realV κ t y p = 0 := fun y ↦ by
      cases hk : cfg.kind p
      · exact False.elim (hnp _ hk)
      · simp [hk]
      · simp [hk]
    have hdv_p : coordDeriv p (fun y ↦ cfg.realV κ t y q) x = 0 :=
      coordDeriv_of_indep p _ x fun s ↦ by
        simp only [SphereChart.realV_apply, cfg.angles_update_nonTheta hnp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ricciTensorCoord_diagonal_of_ne _ hd_ev hpq, hdu_p1, hdu_p2, sub_self, zero_add]
      exact Finset.sum_eq_zero fun rho _ ↦ by rw [hdu_p2, hu_p, hu_p]; ring
    · rw [ricciTensorCoord_diagonal_of_ne _ hd_ev hpq.symm, hdu_p2, hdu_p1, sub_self, zero_add]
      exact Finset.sum_eq_zero fun rho _ ↦ by rw [hdu_p1, hu_p, hu_p]; ring
    · rw [covDerivCovector_diagonal_of_ne _ _ hdx hpq, hdv_p, hv_p,
        ← diagLogHalf_apply (cfg.realD scale κ t) p q x, hu_p]; ring
    · rw [covDerivCovector_diagonal_of_ne _ _ hdx hpq.symm,
        show (fun y ↦ cfg.realV κ t y p) = fun _ ↦ 0 from funext hv_p, coordDeriv_const, hv_p,
        ← diagLogHalf_apply (cfg.realD scale κ t) p q x, hu_p]; ring
  cases hm : cfg.kind mu with
  | theta a =>
    cases hn : cfg.kind nu with
    | theta b =>
      have hab : a ≠ b := fun h ↦ hmn (((cfg.kind_iff_theta mu a).mp hm).trans
        (h ▸ ((cfg.kind_iff_theta nu b).mp hn).symm))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact cfg.metricOffDiag_theta_lt hscale hκ0 hκ1 hx hm hn hlt
      · have hric_symm : ricciTensorCoord (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
            t x mu nu = ricciTensorCoord (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              t x nu mu := by
          rw [ricciTensorCoord_diagonal_of_ne _ hd_ev hmn,
            ricciTensorCoord_diagonal_of_ne _ hd_ev hmn.symm, hdu, hdu, hdu, hdu]
          simp only [hm, hn, uKindDeriv_apply, uThetaDeriv_comm_of_ne (κ t) _ hab, sub_self,
            zero_add]
          rw [Finset.erase_right_comm]
          refine Finset.sum_congr rfl fun rho _ ↦ ?_
          simp only [hdu, hu, hm, hn, uKindDeriv_apply, uKind_apply,
            uThetaDeriv_comm_of_ne (κ t) _ hab.symm]; ring
        have hhsq_symm : (1 / 4 : ℝ) * hSquared (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              (cfg.realB scale κ) t x mu nu =
            (1 / 4 : ℝ) * hSquared (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              (cfg.realB scale κ) t x nu mu := by
          rw [cfg.quarter_hSquared_eq hscale hκ0 hκ1 hx, cfg.quarter_hSquared_eq hscale hκ0 hκ1 hx]
          simp only [hm, hn, hSqKind_apply, hgt, asymm hgt, ↓reduceIte]; ring
        rw [hric_symm, hhsq_symm]
        linarith [cfg.metricOffDiag_theta_lt hscale hκ0 hκ1 hx hn hm hgt]
    | phi k =>
      obtain ⟨_, hric, _, hcov1⟩ :=
        hnonTheta nu mu hmn.symm (fun c hc ↦ by rw [hn] at hc; nomatch hc)
      obtain ⟨_, _, hcov2, _⟩ :=
        hnonTheta nu mu hmn.symm (fun c hc ↦ by rw [hn] at hc; nomatch hc)
      rw [hric, hcov1, hcov2, cfg.quarter_hSquared_eq hscale hκ0 hκ1 hx]
      simp [hm, hn, hSqKind_apply]
    | chi =>
      obtain ⟨_, hric, hcov2, hcov1⟩ := hnonTheta nu mu hmn.symm
        (fun c hc ↦ by rw [hn] at hc; nomatch hc)
      rw [hric, hcov1, hcov2, cfg.quarter_hSquared_eq hscale hκ0 hκ1 hx]
      simp [hm, hn, hSqKind_apply]
  | phi k₁ =>
    obtain ⟨hric, _, hcov1, hcov2⟩ := hnonTheta mu nu hmn (fun c hc ↦ by rw [hm] at hc; nomatch hc)
    rw [hric, hcov1, hcov2, cfg.quarter_hSquared_eq hscale hκ0 hκ1 hx]
    cases hn : cfg.kind nu with
    | theta _ | chi => simp [hm, hSqKind_apply]
    | phi k₂ =>
      have hk : k₁ ≠ k₂ := fun h ↦ hmn (Option.some.inj
        (((cfg.kind_iff_phi mu k₁).mp hm).symm.trans (h ▸ (cfg.kind_iff_phi nu k₂).mp hn)))
      simp [hm, hSqKind_apply, hk]
  | chi =>
    obtain ⟨hric, _, hcov1, hcov2⟩ := hnonTheta mu nu hmn (fun c hc ↦ by rw [hm] at hc; nomatch hc)
    rw [hric, hcov1, hcov2, cfg.quarter_hSquared_eq hscale hκ0 hκ1 hx]
    simp [hm, hSqKind_apply]

private theorem SphereChart.bFieldEq_theta_phi (cfg : SphereChart)
    {scale rate : ℝ} (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ}
    (hdκ : HasDerivAt κ (rate * (κ t ^ 2 - 1)) t) (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    (hrate : scale * rate = kNat cfg.N cfg.m0 cfg.mChi 0)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) {mu nu : Fin cfg.n} {a k : Fin cfg.N}
    (hm : cfg.kind mu = .theta a) (hn : cfg.kind nu = .phi k) :
    -deriv (fun s ↦ cfg.realB scale κ s x mu nu) t =
      (∑ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
          hForm (cfg.realB scale κ) t x lam mu nu) -
        (1 / 2 : ℝ) * divH (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
          (cfg.realB scale κ) t x mu nu +
        coordDeriv mu (fun y ↦ cfg.realW κ t y nu) x -
        coordDeriv nu (fun y ↦ cfg.realW κ t y mu) x := by
  let θ := cfg.angles x
  have hx' := (cfg.mem_regSet_iff x).mp hx
  have hmn : mu ≠ nu := fun h ↦ by rw [h, hn] at hm; nomatch hm
  have hd_ev := cfg.eventually_realD_ne_zero hscale hκ0 hκ1 hx
  have hu : ∀ alpha rho, diagLogHalf (cfg.realD scale κ t) alpha rho x =
      uKind cfg.N (κ t) θ (cfg.kind alpha) (cfg.kind rho) :=
    fun alpha rho ↦ cfg.diagLogHalf_eq_uKind hscale hκ0 hκ1 hx alpha rho
  have hmk1 : mNat cfg.m0 k.1 = 1 := cfg.mNat_eq_one_of_kind_phi hn
  have hw_mu : coordDeriv nu (fun y ↦ cfg.realW κ t y mu) x = 0 := by
    rw [show (fun y ↦ cfg.realW κ t y mu) = fun _ ↦ 0 by ext y; simp [hm], coordDeriv_const]
  have hw_nu : coordDeriv mu (fun y ↦ cfg.realW κ t y nu) x =
      2 * (dNat cfg.N cfg.mChi k.1 + 1) * sphereS cfg.N (κ t) θ k * Real.cos (θ k) ^ 2 *
        uThetaKind cfg.N (κ t) θ a (.phi k) := by
    rw [show (fun y ↦ cfg.realW κ t y nu) =
        fun y ↦ (dNat cfg.N cfg.mChi k.1 + 1) * dKind cfg.N 1 (κ t) (cfg.angles y) (.phi k) by
      ext y; simp [hn, wPhi_apply, dKind_apply]; ring,
      coordDeriv_const_mul, cfg.coordDeriv_angles mu (fun θ' ↦ dKind cfg.N 1 (κ t) θ' (.phi k))]
    simp only [hm, angleDeriv_apply, dKind_apply]
    rw [show (fun s ↦ 1 * (sphereS cfg.N (κ t) (Function.update (cfg.angles x) a s) k *
          Real.cos (Function.update (cfg.angles x) a s k) ^ 2)) =
        fun s ↦ dKind cfg.N 1 (κ t) (Function.update (cfg.angles x) a s) (.phi k) by
      ext s; rw [dKind_apply], (hasDerivAt_dKind 1 hκ0 hκ1 hx' a (.phi k)).deriv]
    simp only [dKind_apply]; ring
  rw [hw_mu, sub_zero, hw_nu,
    divH_diagonal (cfg.realD scale κ) (fun y i j ↦ cfg.realB_skew scale κ t y i j) hd_ev mu nu
      fun lam _ _ ↦ ⟨cfg.hasDerivAt_realD_regSet scale hκ0 hκ1 hx lam lam,
        (cfg.hasDerivAt_hForm_regSet scale hκ1 hx lam mu nu).differentiableAt⟩]
  set T : SphereCoord cfg.N → ℝ := fun ck ↦ match ck with
    | .theta c => -(1 / 2 : ℝ) * (dKind cfg.N scale (κ t) θ (.theta c))⁻¹ *
        (hThetaPairDerivFst cfg.N scale (κ t) θ c a k +
          (((∑ rho, uKind cfg.N (κ t) θ (.theta c) (cfg.kind rho)) -
              2 * vTheta cfg.N cfg.mChi (κ t) θ c -
              2 * uKind cfg.N (κ t) θ (.theta c) (.theta c)) -
            2 * uThetaKind cfg.N (κ t) θ c (.theta a) -
            2 * uThetaKind cfg.N (κ t) θ c (.phi k)) *
            hThetaPair cfg.N scale (κ t) θ c a k)
    | _ => 0
  have hcomb_flux : (∑ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
        hForm (cfg.realB scale κ) t x lam mu nu) -
      (1 / 2 : ℝ) * ∑ lam ∈ (Finset.univ.erase mu).erase nu, (cfg.realD scale κ t x lam)⁻¹ *
        (coordDeriv lam (fun y ↦ hForm (cfg.realB scale κ) t y lam mu nu) x +
          ((∑ rho, diagLogHalf (cfg.realD scale κ t) lam rho x) -
            2 * diagLogHalf (cfg.realD scale κ t) lam lam x -
            2 * diagLogHalf (cfg.realD scale κ t) lam mu x -
            2 * diagLogHalf (cfg.realD scale κ t) lam nu x) *
              hForm (cfg.realB scale κ) t x lam mu nu) =
      ∑ c : Fin cfg.N, T (.theta c) := by
    have hv_sum : (∑ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
          hForm (cfg.realB scale κ) t x lam mu nu) =
        ∑ lam ∈ (Finset.univ.erase mu).erase nu,
          (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
            hForm (cfg.realB scale κ) t x lam mu nu := by
      rw [sum_erase_two hmn]
      have h1 : cfg.realV κ t x nu = 0 := by simp [hn]
      have h2 : hForm (cfg.realB scale κ) t x mu mu nu = 0 := by
        rw [cfg.hForm_eq_hKind scale hκ1 hx]; simp [hm, hn, hKind_apply, hThetaPair_apply]
      linarith [show (cfg.realD scale κ t x mu)⁻¹ * cfg.realV κ t x mu *
          hForm (cfg.realB scale κ) t x mu mu nu = 0 by rw [h2]; ring,
        show (cfg.realD scale κ t x nu)⁻¹ * cfg.realV κ t x nu *
          hForm (cfg.realB scale κ) t x nu mu nu = 0 by rw [h1]; ring]
    rw [hv_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hlam_eq : ∀ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
          hForm (cfg.realB scale κ) t x lam mu nu -
        (1 / 2 : ℝ) * ((cfg.realD scale κ t x lam)⁻¹ *
          (coordDeriv lam (fun y ↦ hForm (cfg.realB scale κ) t y lam mu nu) x +
            ((∑ rho, diagLogHalf (cfg.realD scale κ t) lam rho x) -
              2 * diagLogHalf (cfg.realD scale κ t) lam lam x -
              2 * diagLogHalf (cfg.realD scale κ t) lam mu x -
              2 * diagLogHalf (cfg.realD scale κ t) lam nu x) *
                hForm (cfg.realB scale κ) t x lam mu nu)) =
        T (cfg.kind lam) := fun lam ↦ by
      rw [show coordDeriv lam (fun y ↦ hForm (cfg.realB scale κ) t y lam mu nu) x =
          match cfg.kind lam with
          | .theta c => hKindDerivFst cfg.N scale (κ t) θ c (cfg.kind mu) (cfg.kind nu)
          | _ => 0 by
            rw [coordDeriv_apply]; exact (cfg.hasDerivAt_hForm_regSet scale hκ1 hx lam mu nu).deriv,
        cfg.hForm_eq_hKind scale hκ1 hx lam mu nu, hu, hu, hu,
        show (∑ rho, diagLogHalf (cfg.realD scale κ t) lam rho x) =
          ∑ rho, uKind cfg.N (κ t) θ (cfg.kind lam) (cfg.kind rho) from
            Finset.sum_congr rfl fun rho _ ↦ hu lam rho]
      cases hl : cfg.kind lam with
      | theta c =>
        simp only [T, SphereChart.realD_apply, SphereChart.realV_apply, hl, hm, hn, hKind_apply,
          hKindDerivFst_apply, uKind_apply, θ]; ring
      | phi _ | chi =>
        simp [T, hl, hm, hn, hKind_apply]
    simp_rw [hlam_eq]
    rw [sum_erase_two hmn (fun lam ↦ T (cfg.kind lam)), cfg.sum_sphereCoord T]
    simp [T, hm, hn, hThetaPair_apply, hThetaPairDerivFst_apply]
  rw [hcomb_flux]
  by_cases hka : k < a
  · rw [show (fun s ↦ cfg.realB scale κ s x mu nu) = fun _ ↦ 0 by
      ext s; simp [hm, hn, hka.ne'], deriv_const, neg_zero]
    have hT0 : ∑ c : Fin cfg.N, T (.theta c) = 0 := Finset.sum_eq_zero fun c _ ↦ by
      have hn1 : ¬(c < a ∧ a = k) := fun h ↦ hka.ne' h.2
      have hn2 : ¬(a < c ∧ c = k) := fun h ↦ hka.asymm (h.2 ▸ h.1)
      simp [T, hThetaPair_apply, hThetaPairDerivFst_apply, hn1, hn2]
    rw [hT0]; simp [uThetaKind_apply, hka]
  · by_cases hak : a < k
    · rw [show (fun s ↦ cfg.realB scale κ s x mu nu) = fun _ ↦ 0 by
        ext s; simp [hm, hn, hak.ne], deriv_const, neg_zero]
      rw [Finset.sum_eq_single k]
      · simp only [T, cfg.trace_sub_two_v (κ t) θ k, hThetaPair_apply, hThetaPairDerivFst_apply,
          dKind_apply, uThetaKind_apply, lt_irrefl, hak, hak.ne', asymm hak, and_self, false_and,
          ↓reduceIte, hmk1]
        have hSk : sphereS cfg.N (κ t) θ k ≠ 0 := by
          have hdk := dKind_ne_zero hscale hκ0 hκ1 hx' (.theta k)
          rw [dKind_apply] at hdk; exact right_ne_zero_of_mul hdk
        have hcot_ne : Real.cot (θ k) ≠ 0 := by
          rw [cot_eq_cos_div_sin]; exact div_ne_zero (hx' k).2 (hx' k).1
        have hcot_sq := cot_sq_mul_sphereF_sub_one hκ1 (θ := θ) (k := k) (hx' k).1
        dsimp only [θ] at hSk hcot_ne hcot_sq ⊢
        set lhs := -(1 / 2 : ℝ) * (scale * sphereS cfg.N (κ t) (cfg.angles x) k)⁻¹ *
            (4 * scale * Real.cot (cfg.angles x a) * sphereF cfg.N (κ t) (cfg.angles x) k *
                (sphereF cfg.N (κ t) (cfg.angles x) k - 1) *
              (-(1 + Real.cot (cfg.angles x k) ^ 2) +
                2 * Real.cot (cfg.angles x k) ^ 2 *
                  (2 * sphereF cfg.N (κ t) (cfg.angles x) k - 1)) +
              (Real.cot (cfg.angles x k) *
                    ((2 * dNat cfg.N cfg.mChi k.1 + 1 - 1) * sphereF cfg.N (κ t) (cfg.angles x) k -
                      (dNat cfg.N cfg.mChi k.1 + 1 - 1)) -
                  1 * (Real.cot (cfg.angles x k))⁻¹ - 2 * 0 -
                2 * (Real.cot (cfg.angles x k) * (sphereF cfg.N (κ t) (cfg.angles x) k - 1) -
                  (Real.cot (cfg.angles x k))⁻¹)) *
                (4 * scale * Real.cot (cfg.angles x a) * Real.cot (cfg.angles x k) *
                  sphereF cfg.N (κ t) (cfg.angles x) k *
                  (sphereF cfg.N (κ t) (cfg.angles x) k - 1))) +
          2 * (dNat cfg.N cfg.mChi k.1 + 1) * sphereS cfg.N (κ t) (cfg.angles x) k *
            Real.cos (cfg.angles x k) ^ 2 *
            (Real.cot (cfg.angles x a) * (2 * sphereF cfg.N (κ t) (cfg.angles x) k - 1))
        suffices hlhs : lhs = 0 from hlhs.symm
        apply mul_left_cancel₀ (mul_ne_zero hscale (mul_ne_zero hSk hcot_ne))
        rw [mul_zero]
        have hexp : scale * (sphereS cfg.N (κ t) (cfg.angles x) k * Real.cot (cfg.angles x k)) *
              lhs =
            2 * (dNat cfg.N cfg.mChi k.1 + 1) * Real.cot (cfg.angles x a) *
              Real.cot (cfg.angles x k) * (2 * sphereF cfg.N (κ t) (cfg.angles x) k - 1) *
              scale * (sphereS cfg.N (κ t) (cfg.angles x) k ^ 2 *
                Real.cos (cfg.angles x k) ^ 2 -
                Real.cot (cfg.angles x k) ^ 2 * sphereF cfg.N (κ t) (cfg.angles x) k *
                  (sphereF cfg.N (κ t) (cfg.angles x) k - 1)) := by
          dsimp only [lhs]
          rw [_root_.mul_inv_rev]
          field_simp [hscale, hSk, hcot_ne]
          ring
        rw [hexp, hcot_sq, sub_self, mul_zero]
      · intro c _ hck
        have hn1 : ¬(c < a ∧ a = k) := fun h ↦ hak.ne h.2
        have hn2 : ¬(a < c ∧ c = k) := fun h ↦ hck h.2
        simp [T, hThetaPair_apply, hThetaPairDerivFst_apply, hn1, hn2]
      · intro hm'; exact False.elim (hm' (Finset.mem_univ k))
    · have haeq : a = k := le_antisymm (not_lt.mp hka) (not_lt.mp hak); subst haeq
      have hevB : (fun s ↦ cfg.realB scale κ s x mu nu) =ᶠ[𝓝 t]
          fun s ↦ -scale * Real.cot (θ a) * (sphereF cfg.N (κ s) θ a - 1) := by
        filter_upwards [(continuous_abs.continuousAt.comp hdκ.continuousAt).eventually
          (gt_mem_nhds hκ1)] with s hs
        simp only [SphereChart.realB_apply, hm, hn, ↓reduceIte,
          sphereBIm_eq_neg_cot_mul_sub_one (κ s) hs (hx' a).1, θ]; ring
      have hdB : HasDerivAt (fun s ↦ cfg.realB scale κ s x mu nu)
          (2 * scale * rate * ((1 - κ t ^ 2) / κ t) * Real.cot (θ a) *
            sphereF cfg.N (κ t) θ a * (sphereF cfg.N (κ t) θ a - 1)) t := by
        refine (((hasDerivAt_sphereF_kappa hdκ hκ0 hκ1 θ a).sub_const 1).const_mul
          (-scale * Real.cot (θ a)) |>.congr_of_eventuallyEq hevB).congr_deriv ?_
        ring
      rw [hdB.deriv, sum_fin_split a (fun c ↦ T (.theta c))]
      have hTa : T (.theta a) = 0 := by
        simp [T, hThetaPair_apply, hThetaPairDerivFst_apply]
      have hTgt : ∑ c ∈ Finset.univ.filter (a < ·), T (.theta c) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hac := (Finset.mem_filter.mp hc).2
          simp [T, hThetaPair_apply, hThetaPairDerivFst_apply, asymm hac, hac.ne']
      have hTlt : (∑ c ∈ Finset.univ.filter (· < a), T (.theta c)) =
          -2 * Real.cot (θ a) * sphereF cfg.N (κ t) θ a * (sphereF cfg.N (κ t) θ a - 1) *
            (psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi 0 -
              psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi a.1) := by
        have hstep_c : ∀ c ∈ Finset.univ.filter (· < a), T (.theta c) =
            -2 * Real.cot (θ a) * sphereF cfg.N (κ t) θ a * (sphereF cfg.N (κ t) θ a - 1) *
              (psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi c.1 -
                psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi (c.1 + 1)) := fun c hc ↦ by
          have hca := (Finset.mem_filter.mp hc).2
          have hcot_ne : Real.cot (θ c) ≠ 0 := by
            rw [cot_eq_cos_div_sin]; exact div_ne_zero (hx' c).2 (hx' c).1
          have htel := sphere_telescope_step hκ0 hκ1 (fun j ↦ (hx' j).1) cfg.m0 cfg.mChi c
          dsimp only [T]
          rw [cfg.trace_sub_two_v (κ t) (cfg.angles x) c]
          dsimp only [θ] at hcot_ne htel ⊢
          simp only [hThetaPair_apply, hThetaPairDerivFst_apply, dKind_apply, uThetaKind_apply,
            hca, asymm hca, hca.ne', and_self, ↓reduceIte, kNat_apply] at htel ⊢
          apply mul_left_cancel₀ (mul_ne_zero hscale hcot_ne)
          have hL : scale * Real.cot (cfg.angles x c) *
              (-(1 / 2 : ℝ) * (scale * sphereS cfg.N (κ t) (cfg.angles x) c)⁻¹ *
                (4 * scale * Real.cot (cfg.angles x a) * sphereF cfg.N (κ t) (cfg.angles x) a *
                    (sphereF cfg.N (κ t) (cfg.angles x) a - 1) *
                  (1 + Real.cot (cfg.angles x c) ^ 2 -
                    4 * Real.cot (cfg.angles x c) ^ 2 *
                      (2 * sphereF cfg.N (κ t) (cfg.angles x) a - 1)) +
                  (Real.cot (cfg.angles x c) *
                        ((2 * dNat cfg.N cfg.mChi c.1 + mNat cfg.m0 c.1 - 1) *
                            sphereF cfg.N (κ t) (cfg.angles x) c -
                          (dNat cfg.N cfg.mChi c.1 + mNat cfg.m0 c.1 - 1)) -
                      mNat cfg.m0 c.1 * (Real.cot (cfg.angles x c))⁻¹ -
                    2 * (Real.cot (cfg.angles x c) *
                      (2 * sphereF cfg.N (κ t) (cfg.angles x) a - 1)) -
                    2 * (Real.cot (cfg.angles x c) *
                      (2 * sphereF cfg.N (κ t) (cfg.angles x) a - 1))) *
                    (-4 * scale * Real.cot (cfg.angles x c) * Real.cot (cfg.angles x a) *
                      sphereF cfg.N (κ t) (cfg.angles x) a *
                      (sphereF cfg.N (κ t) (cfg.angles x) a - 1)))) =
              -2 * scale * Real.cot (cfg.angles x c) * Real.cot (cfg.angles x a) *
                sphereF cfg.N (κ t) (cfg.angles x) a *
                (sphereF cfg.N (κ t) (cfg.angles x) a - 1) *
                ((sphereS cfg.N (κ t) (cfg.angles x) c)⁻¹ *
                  (1 + mNat cfg.m0 c.1 + Real.cot (cfg.angles x c) ^ 2 *
                      (dNat cfg.N cfg.mChi c.1 + mNat cfg.m0 c.1) -
                    Real.cot (cfg.angles x c) ^ 2 *
                      (2 * dNat cfg.N cfg.mChi c.1 + mNat cfg.m0 c.1 - 1) *
                      sphereF cfg.N (κ t) (cfg.angles x) c)) := by
            rw [_root_.mul_inv_rev]
            field_simp [hscale, hcot_ne]
            ring
          rw [hL, htel]; ring
        rw [Finset.sum_congr rfl hstep_c, ← Finset.mul_sum,
          show Finset.univ.filter (· < a) = Finset.univ.filter (fun j : Fin cfg.N ↦ j.1 < a.1)
            by rfl, sum_filter_lt_telescope _ a.1 (le_of_lt a.2)]
      have hw_self : 2 * (dNat cfg.N cfg.mChi a.1 + 1) * sphereS cfg.N (κ t) θ a *
            Real.cos (θ a) ^ 2 * uThetaKind cfg.N (κ t) θ a (.phi a) =
          -2 * Real.cot (θ a) * sphereF cfg.N (κ t) θ a * (sphereF cfg.N (κ t) θ a - 1) *
            psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi a.1 := by
        simp only [uThetaKind_apply, lt_irrefl, ↓reduceIte]
        exact cos_sq_mul_uPhi_self hκ0 hκ1 (fun j ↦ (hx' j).1) (hx' a).2 cfg.m0 cfg.mChi hmk1
      have hpsi0 : psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi 0 =
          scale * rate * ((1 - κ t ^ 2) / κ t) := by
        rw [psiNat_apply, ← hrate, pExt_zero]; field_simp [hκ0]
      rw [hTlt, hTa, hTgt, hw_self, hpsi0]; ring

/-- Unified pointwise verification of the complexified generalized Ricci flow equations on any
warped-sphere coordinate chart `cfg : SphereChart` along a running coupling `κ` solving
`κ' = rate * (κ^2 - 1)` with `scale * rate = kNat cfg.N cfg.m0 cfg.mChi 0`. -/
theorem SphereChart.solvesGeneralizedRicciFlowAt (cfg : SphereChart)
    {scale rate : ℝ} (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ}
    (hdκ : HasDerivAt κ (rate * (κ t ^ 2 - 1)) t) (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    (hrate : scale * rate = kNat cfg.N cfg.m0 cfg.mChi 0)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) :
    SolvesGeneralizedRicciFlowAt
      (fun s y ↦ Matrix.diagonal (fun i ↦ (cfg.realD scale κ s y i : ℂ)))
      (fun s y i j ↦ Complex.I * (cfg.realB scale κ s y i j : ℂ))
      (fun s y i ↦ (cfg.realV κ s y i : ℂ))
      (fun s y i ↦ Complex.I * (cfg.realW κ s y i : ℂ)) t x := by
  let θ := cfg.angles x
  have hx' := (cfg.mem_regSet_iff x).mp hx
  have hd_ev := cfg.eventually_realD_ne_zero hscale hκ0 hκ1 hx
  have hdx := hd_ev.self_of_nhds
  have hdu : ∀ a b r, coordDeriv a (diagLogHalf (cfg.realD scale κ t) b r) x =
      uKindDeriv cfg.N (κ t) θ (cfg.kind a) (cfg.kind b) (cfg.kind r) :=
    cfg.coordDeriv_diagLogHalf_eq hscale hκ0 hκ1 hx
  have hu : ∀ alpha rho, diagLogHalf (cfg.realD scale κ t) alpha rho x =
      uKind cfg.N (κ t) θ (cfg.kind alpha) (cfg.kind rho) :=
    fun alpha rho ↦ cfg.diagLogHalf_eq_uKind hscale hκ0 hκ1 hx alpha rho
  have hpsi0 : psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi 0 = scale * rate * ((1 - κ t ^ 2) / κ t) := by
    rw [psiNat_apply, ← hrate, pExt_zero]; field_simp [hκ0]
  refine solvesGeneralizedRicciFlowAt_of_real_diag_imag_B
    (cfg.realD scale κ) (cfg.realB scale κ) (cfg.realV κ) (cfg.realW κ) hd_ev
    (fun mu nu ↦ ?_) (fun mu nu ↦ ?_)
  · by_cases hmn : mu = nu
    · subst hmn; simp only [↓reduceIte]
      have hcomb_cov : ∀ rho ∈ Finset.univ.erase mu,
          coordDeriv rho (fun y ↦ cfg.realD scale κ t y mu) x / (2 * cfg.realD scale κ t x rho) *
            cfg.realV κ t x rho =
          cfg.realD scale κ t x mu * (cfg.realD scale κ t x rho)⁻¹ *
            diagLogHalf (cfg.realD scale κ t) rho mu x * cfg.realV κ t x rho := fun rho _ ↦ by
        have hdm0 := hdx mu; have hdr0 := hdx rho; simp only [diagLogHalf_apply]
        field_simp [hdm0, hdr0]
      have hcov_self : coordDeriv mu (fun y ↦ cfg.realD scale κ t y mu) x /
          (2 * cfg.realD scale κ t x mu) = diagLogHalf (cfg.realD scale κ t) mu mu x := by
        rw [diagLogHalf_apply]
      have hcomb_sum : -(cfg.realD scale κ t x mu * ∑ rho ∈ Finset.univ.erase mu,
            (cfg.realD scale κ t x rho)⁻¹ * (coordDeriv rho
              (diagLogHalf (cfg.realD scale κ t) rho mu) x +
                diagLogHalf (cfg.realD scale κ t) rho mu x *
                  ((∑ lam, diagLogHalf (cfg.realD scale κ t) rho lam x) -
                    2 * diagLogHalf (cfg.realD scale κ t) rho rho x))) +
          2 * ∑ rho ∈ Finset.univ.erase mu, cfg.realD scale κ t x mu *
            (cfg.realD scale κ t x rho)⁻¹ * diagLogHalf (cfg.realD scale κ t) rho mu x *
              cfg.realV κ t x rho =
          -dKind cfg.N scale (κ t) θ (cfg.kind mu) * ∑ rho ∈ Finset.univ.erase mu,
            (dKind cfg.N scale (κ t) θ (cfg.kind rho))⁻¹ *
              (uKindDeriv cfg.N (κ t) θ (cfg.kind rho) (cfg.kind rho) (cfg.kind mu) +
                uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind mu) *
                  ((∑ lam, uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind lam)) -
                    2 * cfg.realV κ t x rho -
                    2 * uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind rho))) := by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun rho _ ↦ ?_
        rw [hdu, hu, hu, show (∑ lam, diagLogHalf (cfg.realD scale κ t) rho lam x) =
          ∑ lam, uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind lam) from
            Finset.sum_congr rfl fun lam _ ↦ hu rho lam, SphereChart.realD_apply,
          SphereChart.realD_apply]; ring
      have hsum2_eq : ∀ ck : SphereCoord cfg.N,
          (∑ rho ∈ Finset.univ.erase mu,
            (dKind cfg.N scale (κ t) θ (cfg.kind rho))⁻¹ *
              (uKindDeriv cfg.N (κ t) θ (cfg.kind rho) (cfg.kind rho) ck +
                uKind cfg.N (κ t) θ (cfg.kind rho) ck *
                  ((∑ lam, uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind lam)) -
                    2 * cfg.realV κ t x rho -
                    2 * uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind rho)))) =
          (∑ a : Fin cfg.N, (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
            (uThetaDeriv cfg.N (κ t) θ a a ck + uThetaKind cfg.N (κ t) θ a ck *
              ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                2 * uKind cfg.N (κ t) θ (.theta a) (.theta a)))) -
          (dKind cfg.N scale (κ t) θ (cfg.kind mu))⁻¹ *
            (uKindDeriv cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu) ck +
              uKind cfg.N (κ t) θ (cfg.kind mu) ck *
                ((∑ lam, uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind lam)) -
                  2 * cfg.realV κ t x mu -
                  2 * uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu))) := fun ck ↦ by
        set G : SphereCoord cfg.N → ℝ := fun c ↦ match c with
          | .theta a => (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
              (uThetaDeriv cfg.N (κ t) θ a a ck + uThetaKind cfg.N (κ t) θ a ck *
                ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                  2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                  2 * uKind cfg.N (κ t) θ (.theta a) (.theta a)))
          | _ => 0
        have hg : ∀ rho, (dKind cfg.N scale (κ t) θ (cfg.kind rho))⁻¹ *
            (uKindDeriv cfg.N (κ t) θ (cfg.kind rho) (cfg.kind rho) ck +
              uKind cfg.N (κ t) θ (cfg.kind rho) ck *
                ((∑ lam, uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind lam)) -
                  2 * cfg.realV κ t x rho -
                  2 * uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind rho))) = G (cfg.kind rho) :=
          fun rho ↦ by
            cases hr : cfg.kind rho <;>
              simp [G, hr, uKindDeriv_apply, uKind_apply, θ]
        simp_rw [hg]; rw [sum_erase_one mu (fun rho ↦ G (cfg.kind rho)), cfg.sum_sphereCoord G]
        simp [G]
      have h_rearrange : ricciTensorCoord (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
            t x mu mu + (1 / 4 : ℝ) * hSquared (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              (cfg.realB scale κ) t x mu mu +
            covDerivCovector (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              (cfg.realV κ) t x mu mu +
            covDerivCovector (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              (cfg.realV κ) t x mu mu =
          2 * coordDeriv mu (fun y ↦ cfg.realV κ t y mu) x -
            2 * uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu) * cfg.realV κ t x mu -
            (∑ rho ∈ Finset.univ.erase mu,
              (uKindDeriv cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu) (cfg.kind rho) +
                uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind rho) ^ 2 -
                uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind rho) *
                  uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu))) +
            (-dKind cfg.N scale (κ t) θ (cfg.kind mu) * ∑ rho ∈ Finset.univ.erase mu,
              (dKind cfg.N scale (κ t) θ (cfg.kind rho))⁻¹ *
                (uKindDeriv cfg.N (κ t) θ (cfg.kind rho) (cfg.kind rho) (cfg.kind mu) +
                  uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind mu) *
                    ((∑ lam, uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind lam)) -
                      2 * cfg.realV κ t x rho -
                      2 * uKind cfg.N (κ t) θ (cfg.kind rho) (cfg.kind rho)))) +
            hSqKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu) := by
        rw [ricciTensorCoord_diagonal_self (cfg.realD scale κ) hd_ev mu fun rho _ ↦
            ⟨cfg.hasDerivAt_realD_regSet scale hκ0 hκ1 hx rho mu,
              cfg.hasDerivAt_realD_regSet scale hκ0 hκ1 hx rho rho,
              (cfg.hasDerivAt_diagLogHalf hscale hκ0 hκ1 hx rho rho mu).differentiableAt⟩,
          cfg.quarter_hSquared_eq hscale hκ0 hκ1 hx, covDerivCovector_diagonal_self _ _ hdx mu,
          hcov_self, Finset.sum_congr rfl hcomb_cov, hu mu mu]
        have hs1 : (∑ rho ∈ Finset.univ.erase mu,
              (coordDeriv mu (diagLogHalf (cfg.realD scale κ t) mu rho) x +
                diagLogHalf (cfg.realD scale κ t) mu rho x ^ 2 -
                diagLogHalf (cfg.realD scale κ t) mu rho x *
                  uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu))) =
            ∑ rho ∈ Finset.univ.erase mu,
              (uKindDeriv cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu) (cfg.kind rho) +
                uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind rho) ^ 2 -
                uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind rho) *
                  uKind cfg.N (κ t) θ (cfg.kind mu) (cfg.kind mu)) :=
          Finset.sum_congr rfl fun rho _ ↦ by rw [hdu, hu]
        rw [hs1]; linear_combination hcomb_sum
      rw [h_rearrange, hsum2_eq (cfg.kind mu)]
      cases hm : cfg.kind mu with
      | chi =>
        have hmChi1 : cfg.mChi = 1 := cfg.mChi_eq_one_of_kind_chi hm
        have hd_lhs : deriv (fun s ↦ cfg.realD scale κ s x mu) t =
            scale * (rate * (κ t ^ 2 - 1) * ∏ j : Fin cfg.N, Real.sin (θ j) ^ 2) := by
          rw [show (fun s ↦ cfg.realD scale κ s x mu) =
            fun s ↦ scale * (κ s * ∏ j : Fin cfg.N, Real.sin (θ j) ^ 2) by
              ext s; simp [hm, dKind_apply, sphereS0_apply, θ]]
          exact ((hdκ.mul_const _).const_mul scale).deriv
        have hdv0 : coordDeriv mu (fun y ↦ cfg.realV κ t y mu) x = 0 := by
          rw [show (fun y ↦ cfg.realV κ t y mu) = fun _ ↦ 0 by
            ext y; simp [hm], coordDeriv_const]
        have hchi_sum : (∑ a : Fin cfg.N, (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
              (uThetaDeriv cfg.N (κ t) θ a a .chi + uThetaKind cfg.N (κ t) θ a .chi *
                ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                  2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                  2 * uKind cfg.N (κ t) θ (.theta a) (.theta a)))) =
            -scale⁻¹ * (psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi 0 -
              psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi cfg.N) := by
          have hstep_a : ∀ a : Fin cfg.N, (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
                (uThetaDeriv cfg.N (κ t) θ a a .chi + uThetaKind cfg.N (κ t) θ a .chi *
                  ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                    2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                    2 * uKind cfg.N (κ t) θ (.theta a) (.theta a))) =
              -scale⁻¹ * (psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi a.1 -
                psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi (a.1 + 1)) := fun a ↦ by
            have hcot_inv := cot_mul_inv_cot (hx' a).1 (hx' a).2
            have htel := sphere_telescope_step hκ0 hκ1 (fun j ↦ (hx' j).1) cfg.m0 cfg.mChi a
            rw [cfg.trace_sub_two_v]
            simp only [dKind_apply, uThetaDeriv_apply, uThetaKind_apply, ↓reduceIte,
              kNat_apply] at htel ⊢
            rw [_root_.mul_inv_rev]
            linear_combination -scale⁻¹ * htel -
              scale⁻¹ * (sphereS cfg.N (κ t) θ a)⁻¹ * mNat cfg.m0 a.1 * hcot_inv
          rw [show (Finset.univ : Finset (Fin cfg.N)) =
              Finset.univ.filter (fun j : Fin cfg.N ↦ j.1 < cfg.N) by ext j; simp,
            Finset.sum_congr rfl fun a _ ↦ hstep_a a, ← Finset.mul_sum,
            sum_filter_lt_telescope _ cfg.N le_rfl]
        have hpsiN : psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi cfg.N = 0 := by
          simp only [psiNat_apply, kNat_apply, dNat_apply, hmChi1, mNat_apply,
            Nat.ne_of_gt cfg.hN, ↓reduceIte]; ring
        rw [hd_lhs, hdv0, hchi_sum, hpsiN, hpsi0]
        simp only [SphereChart.realV_apply, hm, uKind_apply, uKindDeriv_apply, hSqKind_apply,
          dKind_apply, sphereS0_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero,
          Finset.sum_const_zero]
        field_simp [hscale, hκ0]; ring
      | phi k =>
        have hmk1 : mNat cfg.m0 k.1 = 1 := cfg.mNat_eq_one_of_kind_phi hm
        have hd_lhs : deriv (fun s ↦ cfg.realD scale κ s x mu) t =
            scale * (-rate * ((1 - κ t ^ 2) / κ t) * sphereS cfg.N (κ t) θ k *
              (2 * sphereF cfg.N (κ t) θ k - 1) * Real.cos (θ k) ^ 2) := by
          rw [show (fun s ↦ cfg.realD scale κ s x mu) =
            fun s ↦ scale * (sphereS cfg.N (κ s) θ k * Real.cos (θ k) ^ 2) by
              ext s; simp [hm, dKind_apply, θ]]
          exact (((hasDerivAt_sphereS_kappa hdκ hκ0 hκ1 θ k).mul_const _).const_mul scale).deriv
        have hdv0 : coordDeriv mu (fun y ↦ cfg.realV κ t y mu) x = 0 := by
          rw [show (fun y ↦ cfg.realV κ t y mu) = fun _ ↦ 0 by
            ext y; simp [hm], coordDeriv_const]
        rw [hd_lhs, hdv0, sum_fin_split k]
        have hlt_eq : (∑ a ∈ Finset.univ.filter (· < k), (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
              (uThetaDeriv cfg.N (κ t) θ a a (.phi k) + uThetaKind cfg.N (κ t) θ a (.phi k) *
                ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                  2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                  2 * uKind cfg.N (κ t) θ (.theta a) (.theta a)))) =
            scale⁻¹ * (-(2 * sphereF cfg.N (κ t) θ k - 1) *
                (psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi 0 -
                  psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi k.1) +
              8 * sphereF cfg.N (κ t) θ k * (sphereF cfg.N (κ t) θ k - 1) *
                ∑ a ∈ Finset.univ.filter (· < k),
                  (sphereS cfg.N (κ t) θ a)⁻¹ * Real.cot (θ a) ^ 2) := by
          rw [show (∑ a ∈ Finset.univ.filter (· < k), _) =
              ∑ a ∈ Finset.univ.filter (· < k), (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
                (uThetaDeriv cfg.N (κ t) θ a a (.theta k) +
                  uThetaKind cfg.N (κ t) θ a (.theta k) *
                    ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                      2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                      2 * uKind cfg.N (κ t) θ (.theta a) (.theta a))) from
            Finset.sum_congr rfl fun a ha ↦ by
              have hak := (Finset.mem_filter.mp ha).2
              simp [uThetaDeriv_apply, uThetaKind_apply, asymm hak, hak.ne']]
          dsimp only [θ]; rw [cfg.lt_sum_uTheta_eq_psiNat hscale hκ0 hκ1 hx' k]
        have hgt_eq : ∑ a ∈ Finset.univ.filter (k < ·), (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
            (uThetaDeriv cfg.N (κ t) θ a a (.phi k) + uThetaKind cfg.N (κ t) θ a (.phi k) *
              ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                2 * uKind cfg.N (κ t) θ (.theta a) (.theta a))) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            simp [uThetaDeriv_apply, uThetaKind_apply, (Finset.mem_filter.mp ha).2]
        have hself_eq : (dKind cfg.N scale (κ t) θ (.theta k))⁻¹ *
            (uThetaDeriv cfg.N (κ t) θ k k (.phi k) + uThetaKind cfg.N (κ t) θ k (.phi k) *
              ((∑ lam, uKind cfg.N (κ t) θ (.theta k) (cfg.kind lam)) -
                2 * vTheta cfg.N cfg.mChi (κ t) θ k -
                2 * uKind cfg.N (κ t) θ (.theta k) (.theta k))) =
            -scale⁻¹ * (2 * sphereF cfg.N (κ t) θ k - 1) *
              psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi k.1 := by
          have hSk : sphereS cfg.N (κ t) θ k ≠ 0 := by
            have hdk := dKind_ne_zero hscale hκ0 hκ1 hx' (.theta k)
            rw [dKind_apply] at hdk; exact right_ne_zero_of_mul hdk
          have hcot_ne : Real.cot (θ k) ≠ 0 := by
            rw [cot_eq_cos_div_sin]; exact div_ne_zero (hx' k).2 (hx' k).1
          have hfac := factor_psiNat_at hκ0 hκ1 (θ := θ) (k := k) (fun j ↦ (hx' j).1)
            cfg.m0 cfg.mChi
          rw [cfg.trace_sub_two_v]
          simp only [dKind_apply, uThetaDeriv_apply, uThetaKind_apply, lt_irrefl, ↓reduceIte,
            hmk1, kNat_apply] at hfac ⊢
          field_simp [hscale, hSk, hcot_ne]
          linear_combination -Real.cot (θ k) ^ 2 * hfac
        rw [hlt_eq, hself_eq, hgt_eq, hpsi0]
        simp only [SphereChart.realV_apply, hm, uKind_apply, uKindDeriv_apply, hSqKind_apply,
          dKind_apply, ↓reduceIte, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero,
          Finset.sum_const_zero]
        dsimp only [θ]; field_simp [hscale]; ring
      | theta k =>
        have hd_lhs : deriv (fun s ↦ cfg.realD scale κ s x mu) t =
            scale * (-rate * ((1 - κ t ^ 2) / κ t) * sphereS cfg.N (κ t) θ k *
              (2 * sphereF cfg.N (κ t) θ k - 1)) := by
          rw [show (fun s ↦ cfg.realD scale κ s x mu) = fun s ↦ scale * sphereS cfg.N (κ s) θ k by
            ext s; simp [hm, dKind_apply, θ]]
          exact ((hasDerivAt_sphereS_kappa hdκ hκ0 hκ1 θ k).const_mul scale).deriv
        have hdv : coordDeriv mu (fun y ↦ cfg.realV κ t y mu) x =
            -(1 + Real.cot (θ k) ^ 2) * (cfg.mChi * (1 - sphereF cfg.N (κ t) θ k) +
                2 * ∑ j ∈ Finset.univ.filter (k < ·),
                  (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ k)) +
              Real.cot (θ k) * (-2 * cfg.mChi * Real.cot (θ k) * sphereF cfg.N (κ t) θ k *
                  (sphereF cfg.N (κ t) θ k - 1) +
                2 * ∑ j ∈ Finset.univ.filter (k < ·),
                  (4 * Real.cot (θ k) * sphereF cfg.N (κ t) θ j * (sphereF cfg.N (κ t) θ j - 1) -
                    2 * Real.cot (θ k) * sphereF cfg.N (κ t) θ k *
                      (sphereF cfg.N (κ t) θ k - 1))) := by
          rw [show (fun y ↦ cfg.realV κ t y mu) =
            fun y ↦ vTheta cfg.N cfg.mChi (κ t) (cfg.angles y) k by
              ext y; simp [hm],
            cfg.coordDeriv_angles mu (fun θ' ↦ vTheta cfg.N cfg.mChi (κ t) θ' k) x]
          simp only [hm, angleDeriv_apply]
          exact (hasDerivAt_vTheta_self cfg.mChi hκ1 (hx' k).1).deriv
        have hsum2_theta : (∑ a : Fin cfg.N, (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
              (uThetaDeriv cfg.N (κ t) θ a a (.theta k) + uThetaKind cfg.N (κ t) θ a (.theta k) *
                ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                  2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                  2 * uKind cfg.N (κ t) θ (.theta a) (.theta a)))) -
            (dKind cfg.N scale (κ t) θ (.theta k))⁻¹ *
              (uKindDeriv cfg.N (κ t) θ (.theta k) (.theta k) (.theta k) +
                uKind cfg.N (κ t) θ (.theta k) (.theta k) *
                  ((∑ lam, uKind cfg.N (κ t) θ (.theta k) (cfg.kind lam)) -
                    2 * cfg.realV κ t x mu -
                    2 * uKind cfg.N (κ t) θ (.theta k) (.theta k))) =
            scale⁻¹ * (-(2 * sphereF cfg.N (κ t) θ k - 1) *
                (psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi 0 -
                  psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi k.1) +
              8 * sphereF cfg.N (κ t) θ k * (sphereF cfg.N (κ t) θ k - 1) *
                ∑ a ∈ Finset.univ.filter (· < k),
                  (sphereS cfg.N (κ t) θ a)⁻¹ * Real.cot (θ a) ^ 2) := by
          have hv_mu : cfg.realV κ t x mu = vTheta cfg.N cfg.mChi (κ t) θ k := by
            simp [hm, θ]
          have hgt0 : ∑ a ∈ Finset.univ.filter (k < ·), (dKind cfg.N scale (κ t) θ (.theta a))⁻¹ *
              (uThetaDeriv cfg.N (κ t) θ a a (.theta k) + uThetaKind cfg.N (κ t) θ a (.theta k) *
                ((∑ lam, uKind cfg.N (κ t) θ (.theta a) (cfg.kind lam)) -
                  2 * vTheta cfg.N cfg.mChi (κ t) θ a -
                  2 * uKind cfg.N (κ t) θ (.theta a) (.theta a))) = 0 :=
            Finset.sum_eq_zero fun a ha ↦ by
              simp [uThetaDeriv_apply, uThetaKind_apply, (Finset.mem_filter.mp ha).2]
          rw [sum_fin_split k, hv_mu, hgt0,
            show uKindDeriv cfg.N (κ t) θ (.theta k) (.theta k) (.theta k) =
                uThetaDeriv cfg.N (κ t) θ k k (.theta k) from
              by rw [uKindDeriv_apply],
            show uKind cfg.N (κ t) θ (.theta k) (.theta k) =
                uThetaKind cfg.N (κ t) θ k (.theta k) from
              by rw [uKind_apply]]
          dsimp only [θ]; rw [cfg.lt_sum_uTheta_eq_psiNat hscale hκ0 hκ1 hx' k]; ring
        set H : SphereCoord cfg.N → ℝ := fun ck ↦
          uThetaDeriv cfg.N (κ t) θ k k ck + uThetaKind cfg.N (κ t) θ k ck ^ 2 -
            uThetaKind cfg.N (κ t) θ k ck * uThetaKind cfg.N (κ t) θ k (.theta k)
        have hsum1_theta : (∑ rho ∈ Finset.univ.erase mu,
              (uKindDeriv cfg.N (κ t) θ (.theta k) (.theta k) (cfg.kind rho) +
                uKind cfg.N (κ t) θ (.theta k) (cfg.kind rho) ^ 2 -
                uKind cfg.N (κ t) θ (.theta k) (cfg.kind rho) *
                  uKind cfg.N (κ t) θ (.theta k) (.theta k))) =
            -mNat cfg.m0 k.1 * (2 * sphereF cfg.N (κ t) θ k - 1) *
                (1 - Real.cot (θ k) ^ 2 * (sphereF cfg.N (κ t) θ k - 1)) +
              cfg.mChi * (-1 - Real.cot (θ k) ^ 2 * (sphereF cfg.N (κ t) θ k - 1)) +
              2 * ∑ j ∈ Finset.univ.filter (k < ·), H (.theta j) := by
          have hH_eq : ∀ rho : Fin cfg.n,
              uKindDeriv cfg.N (κ t) θ (.theta k) (.theta k) (cfg.kind rho) +
                uKind cfg.N (κ t) θ (.theta k) (cfg.kind rho) ^ 2 -
                uKind cfg.N (κ t) θ (.theta k) (cfg.kind rho) *
                  uKind cfg.N (κ t) θ (.theta k) (.theta k) = H (cfg.kind rho) := fun _ ↦ by
            simp only [uKindDeriv_apply, uKind_apply, H]
          simp_rw [hH_eq]
          rw [sum_erase_one mu (fun rho ↦ H (cfg.kind rho)), cfg.sum_sphereCoord H]
          simp only [hm, sum_fin_split k (fun j ↦ H (.theta j)),
            sum_fin_split k (fun j ↦ mNat cfg.m0 j.1 * H (.phi j))]
          have ht_lt : ∑ j ∈ Finset.univ.filter (· < k), H (.theta j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              simp [H, uThetaDeriv_apply, uThetaKind_apply, (Finset.mem_filter.mp hj).2]
          have hp_lt : ∑ j ∈ Finset.univ.filter (· < k), mNat cfg.m0 j.1 * H (.phi j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              simp [H, uThetaDeriv_apply, uThetaKind_apply, (Finset.mem_filter.mp hj).2]
          have hp_gt : (∑ j ∈ Finset.univ.filter (k < ·), mNat cfg.m0 j.1 * H (.phi j)) =
              ∑ j ∈ Finset.univ.filter (k < ·), H (.theta j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hkj := (Finset.mem_filter.mp hj).2
              have hm1 : mNat cfg.m0 j.1 = 1 := by
                simp [Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k.1) hkj)]
              rw [hm1, one_mul]
              simp only [H, uThetaDeriv_apply, uThetaKind_apply, asymm hkj, hkj.ne', ↓reduceIte]
          have hphi_k : H (.phi k) = -(2 * sphereF cfg.N (κ t) θ k - 1) *
              (1 - Real.cot (θ k) ^ 2 * (sphereF cfg.N (κ t) θ k - 1)) := by
            have hcot_inv := cot_mul_inv_cot (hx' k).1 (hx' k).2
            simp only [H, uThetaDeriv_apply, uThetaKind_apply, lt_irrefl, ↓reduceIte]
            linear_combination -(sphereF cfg.N (κ t) θ k - 1) * hcot_inv
          rw [ht_lt, hp_lt, hp_gt, hphi_k]
          simp only [H, uThetaDeriv_apply, uThetaKind_apply, lt_irrefl, ↓reduceIte]; ring
        have hlocal_tail : 2 * coordDeriv mu (fun y ↦ cfg.realV κ t y mu) x -
              2 * uKind cfg.N (κ t) θ (.theta k) (.theta k) * cfg.realV κ t x mu -
              (∑ rho ∈ Finset.univ.erase mu,
                (uKindDeriv cfg.N (κ t) θ (.theta k) (.theta k) (cfg.kind rho) +
                  uKind cfg.N (κ t) θ (.theta k) (cfg.kind rho) ^ 2 -
                  uKind cfg.N (κ t) θ (.theta k) (cfg.kind rho) *
                    uKind cfg.N (κ t) θ (.theta k) (.theta k))) +
              8 * Real.cot (θ k) ^ 2 *
                (∑ c ∈ Finset.univ.filter (k < ·),
                  sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1)) =
            (2 * sphereF cfg.N (κ t) θ k - 1) * sphereS cfg.N (κ t) θ k *
              psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi k.1 := by
          have hv_mu : cfg.realV κ t x mu = vTheta cfg.N cfg.mChi (κ t) θ k := by
            simp [hm, θ]
          rw [hdv, hv_mu, hsum1_theta]
          simp only [uKind_apply, uThetaKind_apply, lt_irrefl, ↓reduceIte, vTheta_apply]
          have htail_sum : -4 * (1 + Real.cot (θ k) ^ 2) *
                (∑ j ∈ Finset.univ.filter (k < ·),
                  (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ k)) +
              4 * Real.cot (θ k) * (∑ j ∈ Finset.univ.filter (k < ·),
                (4 * Real.cot (θ k) * sphereF cfg.N (κ t) θ j * (sphereF cfg.N (κ t) θ j - 1) -
                  2 * Real.cot (θ k) * sphereF cfg.N (κ t) θ k * (sphereF cfg.N (κ t) θ k - 1))) -
              4 * Real.cot (θ k) ^ 2 * (sphereF cfg.N (κ t) θ k - 1) *
                (∑ j ∈ Finset.univ.filter (k < ·),
                  (sphereF cfg.N (κ t) θ j - sphereF cfg.N (κ t) θ k)) -
              2 * (∑ j ∈ Finset.univ.filter (k < ·), H (.theta j)) +
              8 * Real.cot (θ k) ^ 2 * (∑ j ∈ Finset.univ.filter (k < ·),
                sphereF cfg.N (κ t) θ j * (sphereF cfg.N (κ t) θ j - 1)) =
              2 * ((cfg.N : ℝ) - 1 - k.1) * (2 * sphereF cfg.N (κ t) θ k - 1) *
                (1 - Real.cot (θ k) ^ 2 * (sphereF cfg.N (κ t) θ k - 1)) := by
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib, show (∑ j ∈ Finset.univ.filter (k < ·), _) =
                ∑ _j ∈ Finset.univ.filter (k < ·),
                  2 * (2 * sphereF cfg.N (κ t) θ k - 1) *
                    (1 - Real.cot (θ k) ^ 2 * (sphereF cfg.N (κ t) θ k - 1)) from
                  Finset.sum_congr rfl fun j hj ↦ by
                    have hkj := (Finset.mem_filter.mp hj).2
                    simp only [H, uThetaDeriv_apply, uThetaKind_apply, lt_irrefl, asymm hkj,
                      hkj.ne', ↓reduceIte]; ring,
              Finset.sum_const, nsmul_eq_mul, card_filter_gt]; ring
          rw [← factor_psiNat_at hκ0 hκ1 (θ := θ) (k := k) (fun j ↦ (hx' j).1) cfg.m0 cfg.mChi]
          simp only [kNat_apply, dNat_apply]; linear_combination htail_sum
        rw [hd_lhs]
        have hsq_theta : hSqKind cfg.N (κ t) θ (.theta k) (.theta k) =
            8 * sphereS cfg.N (κ t) θ k * sphereF cfg.N (κ t) θ k *
                (sphereF cfg.N (κ t) θ k - 1) *
                (∑ c ∈ Finset.univ.filter (· < k),
                  (sphereS cfg.N (κ t) θ c)⁻¹ * Real.cot (θ c) ^ 2) +
              8 * Real.cot (θ k) ^ 2 *
                (∑ c ∈ Finset.univ.filter (k < ·),
                  sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1)) := by
          simp [hSqKind_apply]
        rw [hsq_theta, hsum2_theta]
        simp only [dKind_apply, hpsi0]
        have hsc : scale * scale⁻¹ = 1 := mul_inv_cancel₀ hscale
        linear_combination -hlocal_tail -
          (2 * sphereF cfg.N (κ t) θ k - 1) * sphereS cfg.N (κ t) θ k *
            (scale * rate * ((1 - κ t ^ 2) / κ t) -
              psiNat cfg.N (κ t) θ cfg.m0 cfg.mChi k.1) * hsc +
          8 * sphereS cfg.N (κ t) θ k * sphereF cfg.N (κ t) θ k *
            (sphereF cfg.N (κ t) θ k - 1) *
            (∑ c ∈ Finset.univ.filter (· < k),
              (sphereS cfg.N (κ t) θ c)⁻¹ * Real.cot (θ c) ^ 2) * hsc
    · simp only [hmn, ↓reduceIte, neg_zero]
      exact (cfg.metricOffDiag_eq_zero hscale hκ0 hκ1 hx hmn).symm
  · have hb_swap : ∀ p q : Fin cfg.n,
        (-deriv (fun s ↦ cfg.realB scale κ s x p q) t =
          (∑ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
              hForm (cfg.realB scale κ) t x lam p q) -
            (1 / 2 : ℝ) * divH (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              (cfg.realB scale κ) t x p q +
            coordDeriv p (fun y ↦ cfg.realW κ t y q) x -
            coordDeriv q (fun y ↦ cfg.realW κ t y p) x) →
        -deriv (fun s ↦ cfg.realB scale κ s x q p) t =
          (∑ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
              hForm (cfg.realB scale κ) t x lam q p) -
            (1 / 2 : ℝ) * divH (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              (cfg.realB scale κ) t x q p +
            coordDeriv q (fun y ↦ cfg.realW κ t y p) x -
            coordDeriv p (fun y ↦ cfg.realW κ t y q) x := fun p q hpq ↦ by
      have hlhs : deriv (fun s ↦ cfg.realB scale κ s x q p) t =
          -deriv (fun s ↦ cfg.realB scale κ s x p q) t := by
        rw [show (fun s ↦ cfg.realB scale κ s x q p) =
          fun s ↦ (-1 : ℝ) * cfg.realB scale κ s x p q by
            ext s; rw [cfg.realB_skew scale κ s x q p]; ring, deriv_const_mul_field]; ring
      have hh_skew : ∀ y lam, hForm (cfg.realB scale κ) t y lam q p =
          -hForm (cfg.realB scale κ) t y lam p q := fun y lam ↦ by
        rw [hForm_cyclic, hForm_skew_12 (t := t) (fun z i j ↦ cfg.realB_skew scale κ t z i j) y q p
          lam, ← hForm_cyclic]
      have hv_skew : (∑ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
            hForm (cfg.realB scale κ) t x lam q p) =
          -(∑ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
            hForm (cfg.realB scale κ) t x lam p q) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun lam _ ↦ by rw [hh_skew]; ring
      have hdiv_skew : divH (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
            (cfg.realB scale κ) t x q p =
          -divH (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
            (cfg.realB scale κ) t x p q := by
        rw [divH_diagonal (cfg.realD scale κ) (fun y i j ↦ cfg.realB_skew scale κ t y i j)
            hd_ev q p fun lam _ _ ↦ ⟨cfg.hasDerivAt_realD_regSet scale hκ0 hκ1 hx lam lam,
              (cfg.hasDerivAt_hForm_regSet scale hκ1 hx lam q p).differentiableAt⟩,
          divH_diagonal (cfg.realD scale κ) (fun y i j ↦ cfg.realB_skew scale κ t y i j)
            hd_ev p q fun lam _ _ ↦ ⟨cfg.hasDerivAt_realD_regSet scale hκ0 hκ1 hx lam lam,
              (cfg.hasDerivAt_hForm_regSet scale hκ1 hx lam p q).differentiableAt⟩,
          Finset.erase_right_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        have hcd : coordDeriv lam (fun y ↦ hForm (cfg.realB scale κ) t y lam q p) x =
            -coordDeriv lam (fun y ↦ hForm (cfg.realB scale κ) t y lam p q) x := by
          rw [show (fun y ↦ hForm (cfg.realB scale κ) t y lam q p) =
            fun y ↦ (-1 : ℝ) * hForm (cfg.realB scale κ) t y lam p q by
              ext y; exact (hh_skew y lam).trans (by ring), coordDeriv_const_mul]; ring
        rw [hcd, hh_skew x lam]; ring
      rw [hlhs, hv_skew, hdiv_skew]; linarith
    have hb_zero_of_hKind : ∀ p q : Fin cfg.n,
        (∀ s, cfg.realB scale κ s x p q = 0) →
        (∀ ck, hKind cfg.N scale (κ t) θ ck (cfg.kind p) (cfg.kind q) = 0) →
        (∀ c, hKindDerivFst cfg.N scale (κ t) θ c (cfg.kind p) (cfg.kind q) = 0) →
        coordDeriv p (fun y ↦ cfg.realW κ t y q) x = 0 →
        coordDeriv q (fun y ↦ cfg.realW κ t y p) x = 0 →
        -deriv (fun s ↦ cfg.realB scale κ s x p q) t =
          (∑ lam, (cfg.realD scale κ t x lam)⁻¹ * cfg.realV κ t x lam *
              hForm (cfg.realB scale κ) t x lam p q) -
            (1 / 2 : ℝ) * divH (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
              (cfg.realB scale κ) t x p q +
            coordDeriv p (fun y ↦ cfg.realW κ t y q) x -
            coordDeriv q (fun y ↦ cfg.realW κ t y p) x :=
      fun p q hB0 hh0 hhd0 hw1 hw2 ↦ by
        rw [show (fun s ↦ cfg.realB scale κ s x p q) = fun _ ↦ 0 from funext hB0, deriv_const,
          neg_zero, hw1, hw2, Finset.sum_eq_zero fun lam _ ↦ by
            rw [cfg.hForm_eq_hKind scale hκ1 hx, hh0]; ring,
          divH_diagonal (cfg.realD scale κ) (fun y i j ↦ cfg.realB_skew scale κ t y i j)
            hd_ev p q fun lam _ _ ↦ ⟨cfg.hasDerivAt_realD_regSet scale hκ0 hκ1 hx lam lam,
              (cfg.hasDerivAt_hForm_regSet scale hκ1 hx lam p q).differentiableAt⟩]
        have hdiv0 : (∑ lam ∈ (Finset.univ.erase p).erase q, (cfg.realD scale κ t x lam)⁻¹ *
            (coordDeriv lam (fun y ↦ hForm (cfg.realB scale κ) t y lam p q) x +
              ((∑ rho, diagLogHalf (cfg.realD scale κ t) lam rho x) -
                2 * diagLogHalf (cfg.realD scale κ t) lam lam x -
                2 * diagLogHalf (cfg.realD scale κ t) lam p x -
                2 * diagLogHalf (cfg.realD scale κ t) lam q x) *
                  hForm (cfg.realB scale κ) t x lam p q)) = 0 :=
          Finset.sum_eq_zero fun lam _ ↦ by
            have hcd : coordDeriv lam (fun y ↦ hForm (cfg.realB scale κ) t y lam p q) x =
                match cfg.kind lam with
                | .theta c => hKindDerivFst cfg.N scale (κ t) θ c (cfg.kind p) (cfg.kind q)
                | _ => 0 := by
              rw [coordDeriv_apply]; exact (cfg.hasDerivAt_hForm_regSet scale hκ1 hx lam p q).deriv
            rw [hcd, cfg.hForm_eq_hKind scale hκ1 hx, hh0]
            cases cfg.kind lam <;> simp [hhd0]
        rw [hdiv0]; ring
    cases hm : cfg.kind mu with
    | theta a =>
      cases hn : cfg.kind nu with
      | phi k => exact cfg.bFieldEq_theta_phi hscale hdκ hκ0 hκ1 hrate hx hm hn
      | chi =>
        refine hb_zero_of_hKind mu nu (fun s ↦ by simp [hm, hn])
          (fun ck ↦ by cases ck <;> simp [hm, hn, hKind_apply])
          (fun c ↦ by simp [hm, hn, hKindDerivFst_apply]) ?_ ?_
        · rw [show (fun y ↦ cfg.realW κ t y nu) = fun _ ↦ 0 by
            ext y; simp [hn], coordDeriv_const]
        · rw [show (fun y ↦ cfg.realW κ t y mu) = fun _ ↦ 0 by
            ext y; simp [hm], coordDeriv_const]
      | theta b =>
        rw [show (fun s ↦ cfg.realB scale κ s x mu nu) = fun _ ↦ 0 by
            ext s; simp [hm, hn], deriv_const, neg_zero,
          show (fun y ↦ cfg.realW κ t y nu) = fun _ ↦ 0 by
            ext y; simp [hn],
          show (fun y ↦ cfg.realW κ t y mu) = fun _ ↦ 0 by
            ext y; simp [hm],
          coordDeriv_const, coordDeriv_const,
          Finset.sum_eq_zero fun lam _ ↦ by
            rw [cfg.hForm_eq_hKind scale hκ1 hx]
            cases hk : cfg.kind lam <;> simp [hk, hm, hn, hKind_apply],
          divH_diagonal (cfg.realD scale κ) (fun y i j ↦ cfg.realB_skew scale κ t y i j)
            hd_ev mu nu fun lam _ _ ↦ ⟨cfg.hasDerivAt_realD_regSet scale hκ0 hκ1 hx lam lam,
              (cfg.hasDerivAt_hForm_regSet scale hκ1 hx lam mu nu).differentiableAt⟩,
          Finset.sum_eq_zero fun lam _ ↦ ?_]; · ring
        have hcd : coordDeriv lam (fun y ↦ hForm (cfg.realB scale κ) t y lam mu nu) x =
            match cfg.kind lam with
            | .theta c => hKindDerivFst cfg.N scale (κ t) θ c (cfg.kind mu) (cfg.kind nu)
            | _ => 0 := by
          rw [coordDeriv_apply]; exact (cfg.hasDerivAt_hForm_regSet scale hκ1 hx lam mu nu).deriv
        rw [hcd, cfg.hForm_eq_hKind scale hκ1 hx]
        cases hl : cfg.kind lam with
        | theta c | chi => simp [hm, hn, hKind_apply, hKindDerivFst_apply]
        | phi k => simp [hu, hl, uKind_apply]
    | phi k =>
      cases hn : cfg.kind nu with
      | theta a => exact hb_swap nu mu (cfg.bFieldEq_theta_phi hscale hdκ hκ0 hκ1 hrate hx hn hm)
      | phi k₂ =>
        refine hb_zero_of_hKind mu nu (fun s ↦ by simp [hm, hn])
          (fun ck ↦ by cases ck <;> simp [hm, hn, hKind_apply])
          (fun c ↦ by simp [hm, hn, hKindDerivFst_apply])
          (coordDeriv_of_indep mu _ x fun s ↦ by
            simp only [SphereChart.realW_apply,
              cfg.angles_update_nonTheta (fun c hc ↦ by rw [hm] at hc; nomatch hc)])
          (coordDeriv_of_indep nu _ x fun s ↦ by
            simp only [SphereChart.realW_apply,
              cfg.angles_update_nonTheta (fun c hc ↦ by rw [hn] at hc; nomatch hc)])
      | chi =>
        refine hb_zero_of_hKind mu nu (fun s ↦ by simp [hm, hn])
          (fun ck ↦ by cases ck <;> simp [hm, hn, hKind_apply])
          (fun c ↦ by simp [hm, hn, hKindDerivFst_apply])
          ?_ (coordDeriv_of_indep nu _ x fun s ↦ by
            simp only [SphereChart.realW_apply,
              cfg.angles_update_nonTheta (fun c hc ↦ by rw [hn] at hc; nomatch hc)])
        rw [show (fun y ↦ cfg.realW κ t y nu) = fun _ ↦ 0 by
          ext y; simp [hn], coordDeriv_const]
    | chi =>
      refine hb_zero_of_hKind mu nu (fun s ↦ by
          cases hn : cfg.kind nu <;> simp [hm, hn])
        (fun ck ↦ by cases ck <;> cases cfg.kind nu <;> simp [hm, hKind_apply])
        (fun c ↦ by cases cfg.kind nu <;> simp [hm, hKindDerivFst_apply])
        (coordDeriv_of_indep mu _ x fun s ↦ by
          simp only [SphereChart.realW_apply,
            cfg.angles_update_nonTheta (fun c hc ↦ by rw [hm] at hc; nomatch hc)])
        ?_
      rw [show (fun y ↦ cfg.realW κ t y mu) = fun _ ↦ 0 by
        ext y; simp [hm], coordDeriv_const]

/-! ### 2. Coordinate-Permutation Invariance of Generalized Ricci Flow -/

section PermInvariance

variable {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

private theorem submatrix_inv_perm {𝕜' : Type*} [Field 𝕜'] (e : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) 𝕜') :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  by_cases hu : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hsum : (∑ k : Fin n, M (e i) (e k) * M⁻¹ (e k) (e j)) =
        ∑ k : Fin n, M (e i) k * M⁻¹ k (e j) :=
      Equiv.sum_comp e (fun k ↦ M (e i) k * M⁻¹ k (e j))
    rw [hsum]
    have hmul : (M * M⁻¹) (e i) (e j) = (1 : Matrix (Fin n) (Fin n) 𝕜') (e i) (e j) := by
      rw [Matrix.mul_nonsing_inv _ hu]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hmul
  · have hdet : (M.submatrix e e).det = M.det := by simp
    have hu' : ¬IsUnit (M.submatrix e e).det := hdet ▸ hu
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hu', Matrix.nonsing_inv_apply_not_isUnit _ hu]
    rfl

private theorem coordDeriv_comp_perm (e : Equiv.Perm (Fin n)) (i : Fin n) (f : (Fin n → ℝ) → 𝕜)
    (x : Fin n → ℝ) :
    coordDeriv i (fun y ↦ f (y ∘ e.symm)) x = coordDeriv (e i) f (x ∘ e.symm) := by
  have hupd : ∀ s : ℝ, Function.update x i s ∘ e.symm = Function.update (x ∘ e.symm) (e i) s := by
    intro s; ext a
    by_cases ha : a = e i
    · subst ha; simp
    · simp [ha, show e.symm a ≠ i from fun h ↦ ha (by rw [← h, e.apply_symm_apply])]
  simp only [coordDeriv_apply, Function.comp_apply, e.symm_apply_apply]
  congr 1; funext s; rw [hupd s]

private theorem christoffel_comp_perm (e : Equiv.Perm (Fin n))
    (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (x : Fin n → ℝ)
    (lam mu nu : Fin n) :
    christoffel (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e) t x lam mu nu =
      christoffel G t (x ∘ e.symm) (e lam) (e mu) (e nu) := by
  simp only [christoffel_apply, submatrix_inv_perm, Matrix.submatrix_apply]
  congr 1
  have hsum : (∑ rho : Fin n, (G t (x ∘ e.symm))⁻¹ (e lam) (e rho) *
        (coordDeriv mu (fun y ↦ G t (y ∘ e.symm) (e rho) (e nu)) x +
          coordDeriv nu (fun y ↦ G t (y ∘ e.symm) (e rho) (e mu)) x -
          coordDeriv rho (fun y ↦ G t (y ∘ e.symm) (e mu) (e nu)) x)) =
      ∑ rho : Fin n, (G t (x ∘ e.symm))⁻¹ (e lam) (e rho) *
        (coordDeriv (e mu) (fun y ↦ G t y (e rho) (e nu)) (x ∘ e.symm) +
          coordDeriv (e nu) (fun y ↦ G t y (e rho) (e mu)) (x ∘ e.symm) -
          coordDeriv (e rho) (fun y ↦ G t y (e mu) (e nu)) (x ∘ e.symm)) :=
    Finset.sum_congr rfl fun rho _ ↦ by
      rw [coordDeriv_comp_perm e mu (fun y ↦ G t y (e rho) (e nu)) x,
        coordDeriv_comp_perm e nu (fun y ↦ G t y (e rho) (e mu)) x,
        coordDeriv_comp_perm e rho (fun y ↦ G t y (e mu) (e nu)) x]
  rw [hsum]
  exact Equiv.sum_comp e fun rho ↦ (G t (x ∘ e.symm))⁻¹ (e lam) rho *
    (coordDeriv (e mu) (fun y ↦ G t y rho (e nu)) (x ∘ e.symm) +
      coordDeriv (e nu) (fun y ↦ G t y rho (e mu)) (x ∘ e.symm) -
      coordDeriv rho (fun y ↦ G t y (e mu) (e nu)) (x ∘ e.symm))

private theorem riemannTensor_comp_perm (e : Equiv.Perm (Fin n))
    (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (x : Fin n → ℝ)
    (rho sigma mu nu : Fin n) :
    riemannTensor (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e) t x rho sigma mu nu =
      riemannTensor G t (x ∘ e.symm) (e rho) (e sigma) (e mu) (e nu) := by
  simp only [riemannTensor_apply]
  have h1 : coordDeriv mu (fun y ↦ christoffel (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e)
      t y rho nu sigma) x =
      coordDeriv (e mu) (fun y ↦ christoffel G t y (e rho) (e nu) (e sigma)) (x ∘ e.symm) := by
    rw [show (fun y ↦ christoffel (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e) t y rho nu sigma)
        = fun y ↦ christoffel G t (y ∘ e.symm) (e rho) (e nu) (e sigma) from
      funext fun y ↦ christoffel_comp_perm e G t y rho nu sigma]
    exact coordDeriv_comp_perm e mu (fun y ↦ christoffel G t y (e rho) (e nu) (e sigma)) x
  have h2 : coordDeriv nu (fun y ↦ christoffel (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e)
      t y rho mu sigma) x =
      coordDeriv (e nu) (fun y ↦ christoffel G t y (e rho) (e mu) (e sigma)) (x ∘ e.symm) := by
    rw [show (fun y ↦ christoffel (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e) t y rho mu sigma)
        = fun y ↦ christoffel G t (y ∘ e.symm) (e rho) (e mu) (e sigma) from
      funext fun y ↦ christoffel_comp_perm e G t y rho mu sigma]
    exact coordDeriv_comp_perm e nu (fun y ↦ christoffel G t y (e rho) (e mu) (e sigma)) x
  have h3 : (∑ lam : Fin n,
        (christoffel (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e) t x rho mu lam *
          christoffel (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e) t x lam nu sigma -
        christoffel (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e) t x rho nu lam *
          christoffel (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e) t x lam mu sigma)) =
      ∑ lam : Fin n,
        (christoffel G t (x ∘ e.symm) (e rho) (e mu) lam *
          christoffel G t (x ∘ e.symm) lam (e nu) (e sigma) -
        christoffel G t (x ∘ e.symm) (e rho) (e nu) lam *
          christoffel G t (x ∘ e.symm) lam (e mu) (e sigma)) := by
    simp_rw [christoffel_comp_perm]
    exact Equiv.sum_comp e fun lam ↦
      christoffel G t (x ∘ e.symm) (e rho) (e mu) lam *
        christoffel G t (x ∘ e.symm) lam (e nu) (e sigma) -
      christoffel G t (x ∘ e.symm) (e rho) (e nu) lam *
        christoffel G t (x ∘ e.symm) lam (e mu) (e sigma)
  rw [h1, h2, h3]

private theorem ricciTensorCoord_comp_perm (e : Equiv.Perm (Fin n))
    (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (x : Fin n → ℝ)
    (mu nu : Fin n) :
    ricciTensorCoord (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e) t x mu nu =
      ricciTensorCoord G t (x ∘ e.symm) (e mu) (e nu) := by
  simp only [ricciTensorCoord_apply, riemannTensor_comp_perm]
  exact Equiv.sum_comp e fun rho ↦ riemannTensor G t (x ∘ e.symm) rho (e mu) rho (e nu)

private theorem covDerivCovector_comp_perm (e : Equiv.Perm (Fin n))
    (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    covDerivCovector (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e)
        (fun s y ↦ V s (y ∘ e.symm) ∘ e) t x mu nu =
      covDerivCovector G V t (x ∘ e.symm) (e mu) (e nu) := by
  simp only [covDerivCovector_apply, Function.comp_apply, christoffel_comp_perm]
  rw [coordDeriv_comp_perm e mu (fun y ↦ V t y (e nu)) x]
  congr 1
  exact Equiv.sum_comp e fun lam ↦ christoffel G t (x ∘ e.symm) lam (e mu) (e nu) *
    V t (x ∘ e.symm) lam

private theorem hForm_comp_perm (e : Equiv.Perm (Fin n))
    (B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (x : Fin n → ℝ)
    (lam mu nu : Fin n) :
    hForm (fun s y ↦ (B s (y ∘ e.symm)).submatrix e e) t x lam mu nu =
      hForm B t (x ∘ e.symm) (e lam) (e mu) (e nu) := by
  simp only [hForm_apply, Matrix.submatrix_apply]
  rw [coordDeriv_comp_perm e lam (fun y ↦ B t y (e mu) (e nu)) x,
    coordDeriv_comp_perm e mu (fun y ↦ B t y (e nu) (e lam)) x,
    coordDeriv_comp_perm e nu (fun y ↦ B t y (e lam) (e mu)) x]

private theorem hUpper1_comp_perm (e : Equiv.Perm (Fin n))
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (x : Fin n → ℝ)
    (lam mu nu : Fin n) :
    hUpper1 (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e)
        (fun s y ↦ (B s (y ∘ e.symm)).submatrix e e) t x lam mu nu =
      hUpper1 G B t (x ∘ e.symm) (e lam) (e mu) (e nu) := by
  simp only [hUpper1_apply, submatrix_inv_perm, Matrix.submatrix_apply, hForm_comp_perm]
  exact Equiv.sum_comp e fun rho ↦
    (G t (x ∘ e.symm))⁻¹ (e lam) rho * hForm B t (x ∘ e.symm) rho (e mu) (e nu)

private theorem divH_comp_perm (e : Equiv.Perm (Fin n))
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (x : Fin n → ℝ)
    (mu nu : Fin n) :
    divH (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e)
        (fun s y ↦ (B s (y ∘ e.symm)).submatrix e e) t x mu nu =
      divH G B t (x ∘ e.symm) (e mu) (e nu) := by
  simp only [divH_apply]
  have hterm : ∀ lam : Fin n,
      (coordDeriv lam (fun y ↦ hUpper1 (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e)
          (fun s z ↦ (B s (z ∘ e.symm)).submatrix e e) t y lam mu nu) x +
        ∑ rho, christoffel (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e) t x lam lam rho *
          hUpper1 (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e)
            (fun s z ↦ (B s (z ∘ e.symm)).submatrix e e) t x rho mu nu -
        ∑ rho, christoffel (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e) t x rho lam mu *
          hUpper1 (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e)
            (fun s z ↦ (B s (z ∘ e.symm)).submatrix e e) t x lam rho nu -
        ∑ rho, christoffel (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e) t x rho lam nu *
          hUpper1 (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e)
            (fun s z ↦ (B s (z ∘ e.symm)).submatrix e e) t x lam mu rho) =
      (coordDeriv (e lam) (fun y ↦ hUpper1 G B t y (e lam) (e mu) (e nu)) (x ∘ e.symm) +
        ∑ rho, christoffel G t (x ∘ e.symm) (e lam) (e lam) rho *
          hUpper1 G B t (x ∘ e.symm) rho (e mu) (e nu) -
        ∑ rho, christoffel G t (x ∘ e.symm) rho (e lam) (e mu) *
          hUpper1 G B t (x ∘ e.symm) (e lam) rho (e nu) -
        ∑ rho, christoffel G t (x ∘ e.symm) rho (e lam) (e nu) *
          hUpper1 G B t (x ∘ e.symm) (e lam) (e mu) rho) := by
    intro lam
    have hcd : coordDeriv lam (fun y ↦ hUpper1 (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e)
          (fun s z ↦ (B s (z ∘ e.symm)).submatrix e e) t y lam mu nu) x =
        coordDeriv (e lam) (fun y ↦ hUpper1 G B t y (e lam) (e mu) (e nu)) (x ∘ e.symm) := by
      rw [show (fun y ↦ hUpper1 (fun s z ↦ (G s (z ∘ e.symm)).submatrix e e)
            (fun s z ↦ (B s (z ∘ e.symm)).submatrix e e) t y lam mu nu) =
          fun y ↦ hUpper1 G B t (y ∘ e.symm) (e lam) (e mu) (e nu) from
        funext fun y ↦ hUpper1_comp_perm e G B t y lam mu nu]
      exact coordDeriv_comp_perm e lam (fun y ↦ hUpper1 G B t y (e lam) (e mu) (e nu)) x
    rw [hcd]
    simp_rw [christoffel_comp_perm, hUpper1_comp_perm]
    have hs1 := Equiv.sum_comp e fun rho ↦
      christoffel G t (x ∘ e.symm) (e lam) (e lam) rho *
        hUpper1 G B t (x ∘ e.symm) rho (e mu) (e nu)
    have hs2 := Equiv.sum_comp e fun rho ↦
      christoffel G t (x ∘ e.symm) rho (e lam) (e mu) *
        hUpper1 G B t (x ∘ e.symm) (e lam) rho (e nu)
    have hs3 := Equiv.sum_comp e fun rho ↦
      christoffel G t (x ∘ e.symm) rho (e lam) (e nu) *
        hUpper1 G B t (x ∘ e.symm) (e lam) (e mu) rho
    rw [hs1, hs2, hs3]
  simp_rw [hterm]
  exact Equiv.sum_comp e fun lam ↦
    coordDeriv lam (fun y ↦ hUpper1 G B t y lam (e mu) (e nu)) (x ∘ e.symm) +
      ∑ rho, christoffel G t (x ∘ e.symm) lam lam rho *
        hUpper1 G B t (x ∘ e.symm) rho (e mu) (e nu) -
      ∑ rho, christoffel G t (x ∘ e.symm) rho lam (e mu) *
        hUpper1 G B t (x ∘ e.symm) lam rho (e nu) -
      ∑ rho, christoffel G t (x ∘ e.symm) rho lam (e nu) *
        hUpper1 G B t (x ∘ e.symm) lam (e mu) rho

private theorem hSquared_comp_perm (e : Equiv.Perm (Fin n))
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (x : Fin n → ℝ)
    (mu nu : Fin n) :
    hSquared (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e)
        (fun s y ↦ (B s (y ∘ e.symm)).submatrix e e) t x mu nu =
      hSquared G B t (x ∘ e.symm) (e mu) (e nu) := by
  simp only [hSquared_apply, submatrix_inv_perm, Matrix.submatrix_apply, hForm_comp_perm]
  let y := x ∘ e.symm
  let F (k l a b : Fin n) := (G t y)⁻¹ k a * (G t y)⁻¹ l b *
    hForm B t y (e mu) k l * hForm B t y (e nu) a b
  change (∑ k, ∑ l, ∑ a, ∑ b, F (e k) (e l) (e a) (e b)) = ∑ k, ∑ l, ∑ a, ∑ b, F k l a b
  have hb (k l a : Fin n) := Equiv.sum_comp e fun b ↦ F k l a b
  have ha (k l : Fin n) :=
    (Finset.sum_congr rfl fun a _ ↦ hb k l (e a)).trans (Equiv.sum_comp e fun a ↦ ∑ b, F k l a b)
  have hl (k : Fin n) := (Finset.sum_congr rfl fun l _ ↦ ha k (e l)).trans <|
    Equiv.sum_comp e fun l ↦ ∑ a, ∑ b, F k l a b
  exact (Finset.sum_congr rfl fun k _ ↦ hl (e k)).trans
    (Equiv.sum_comp e fun k ↦ ∑ l, ∑ a, ∑ b, F k l a b)

/-- Coordinate-permutation invariance of `SolvesGeneralizedRicciFlowAt` under pulling back along
`y ↦ y ∘ e.symm`. -/
theorem solvesGeneralizedRicciFlowAt_comp_perm (e : Equiv.Perm (Fin n))
    {G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)} {t : ℝ} {x : Fin n → ℝ}
    (h : SolvesGeneralizedRicciFlowAt G B V omega t (x ∘ e.symm)) :
    SolvesGeneralizedRicciFlowAt
      (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e)
      (fun s y ↦ (B s (y ∘ e.symm)).submatrix e e)
      (fun s y ↦ (V s (y ∘ e.symm)) ∘ e)
      (fun s y ↦ (omega s (y ∘ e.symm)) ∘ e) t x := by
  rw [solvesGeneralizedRicciFlowAt_iff] at h ⊢
  refine ⟨fun mu nu ↦ ?_, fun mu nu ↦ ?_⟩
  · simpa only [Matrix.submatrix_apply, ricciTensorCoord_comp_perm, hSquared_comp_perm,
      covDerivCovector_comp_perm] using h.1 (e mu) (e nu)
  · simp only [Matrix.submatrix_apply, submatrix_inv_perm, Function.comp_apply,
      hForm_comp_perm, divH_comp_perm, covDerivCovector_comp_perm]
    let y := x ∘ e.symm
    let K (lam rho : Fin n) := (G t y)⁻¹ lam rho * V t y rho * hForm B t y lam (e mu) (e nu)
    have hsum1 (lam : Fin n) := Equiv.sum_comp e fun rho ↦ K lam rho
    have hsum : (∑ lam, ∑ rho, (G t y)⁻¹ (e lam) (e rho) * V t y (e rho) *
          hForm B t y (e lam) (e mu) (e nu)) =
        ∑ lam, ∑ rho, K lam rho :=
      (Finset.sum_congr rfl fun lam _ ↦ hsum1 (e lam)).trans <|
        Equiv.sum_comp e fun lam ↦ ∑ rho, K lam rho
    rw [hsum]; exact h.2 (e mu) (e nu)

/-- Coordinate-permutation invariance of `SolvesGeneralizedRicciFlowOn` under pulling back along
`y ↦ y ∘ e.symm` mapping `U'` into `U`. -/
theorem solvesGeneralizedRicciFlowOn_comp_perm (e : Equiv.Perm (Fin n))
    {T : Set ℝ} {U U' : Set (Fin n → ℝ)} (hU : ∀ x ∈ U', x ∘ e.symm ∈ U)
    {G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)}
    (h : SolvesGeneralizedRicciFlowOn T U G B V omega) :
    SolvesGeneralizedRicciFlowOn T U'
      (fun s y ↦ (G s (y ∘ e.symm)).submatrix e e)
      (fun s y ↦ (B s (y ∘ e.symm)).submatrix e e)
      (fun s y ↦ (V s (y ∘ e.symm)) ∘ e)
      (fun s y ↦ (omega s (y ∘ e.symm)) ∘ e) := by
  rw [solvesGeneralizedRicciFlowOn_iff] at h ⊢
  exact fun t ht x hx ↦ solvesGeneralizedRicciFlowAt_comp_perm e (h t ht (x ∘ e.symm) (hU x hx))

end PermInvariance

end Papers.arxiv_2505_22589
