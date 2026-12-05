module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13519.WeakStableDensity

import Papers.arxiv_2512_13519.NonElementaryMatrices
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
/-!
# Density of Horocycle Orbits for Horocyclic Limit Points

This module formalizes Hedlund's density equivalence from Section 2.4 of Amadou Sy and Masseye
Gaye, *R\'ecurrence ou non minimalit\'e des adh\'erences des orbites irr\'eguli\`eres du flot
horocyclique de finesse infinie* (`arXiv:2512.13519v2`, `Minimality.tex`): for a non-elementary
discrete subgroup `Γ ≤ PSL(2, ℝ)` and `u = unitTangentProj Γ g ∈ T¹Σ`, the horocycle orbit
`h_ℝ(u)` is dense in the non-wandering set `Ω_h` if and only if `g • ∞ ∈ Λ_h(Γ)`.

## Main declarations

* `Papers.arxiv_2512_13519.isDenseHorocycleOrbit_iff`: `h_ℝ(u)` is dense in `Ω_h` if and only if
  `u^+ ∈ Λ_h(Γ)` (Section 2.4, first equivalence).

## Source correspondence

* `Minimality.tex` (`arXiv:2512.13519v2`):
  - Section 2.4: `isDenseHorocycleOrbit_iff`.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty mk_smul_infty_eq_infty_iff mk_smul_infty_eq_coe_iff)
open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero
  exists_eq_upperRightHom_mul_dilation upperRightHom_smul)
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519
private theorem closure_horocycleOrbit_one_eq_nonWandering (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ)
    (hh : (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ) :
    closure (horocycleOrbit Γ (unitTangentProj Γ 1)) = nonWanderingHorocycle Γ := by
  classical
  have := continuousSMul_psl_onePoint
  refine Subset.antisymm (closure_minimal ?_ (isClosed_nonWanderingHorocycle Γ)) ?_
  · rintro _ ⟨s, rfl⟩
    dsimp only
    rw [surfaceHorocycleFlow_unitTangentProj, mem_nonWanderingHorocycle_iff,
      horocycleFlow_smul_infty, one_smul]
    exact hh.1
  · have hex_α (n : ℕ) : ∃ α : Γ, (n : ℝ) + 1 < ((α : PSL(2, ℝ)) • UpperHalfPlane.I).im := by
      by_contra hall
      push Not at hall
      exact (infty_notMem_horocyclicLimitSet_iff Γ hh.1).mpr
        ⟨(n : ℝ) + 1, by positivity, hall⟩ hh
    choose α hα using hex_α
    let γ : ℕ → Γ := fun n ↦ (α n)⁻¹
    let w : ℕ → ℍ := fun n ↦ (γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I
    have hw_eq (n : ℕ) : w n = (α n : PSL(2, ℝ)) • UpperHalfPlane.I := by
      simp [w, γ]
    have hw_im_top : Tendsto (fun n ↦ (w n).im) atTop atTop := by
      rw [tendsto_atTop]
      intro R
      obtain ⟨N, hN⟩ := exists_nat_gt R
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      rw [hw_eq]
      linarith [hα n]
    let s : ℕ → ℝ := fun n ↦ (w n).re
    let t : ℕ → ℝ := fun n ↦ Real.log ((w n).im)
    have ht_top : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp hw_im_top
    have hfixI (n : ℕ) :
        ((γ n : PSL(2, ℝ)) * geodesicFlow (t n) (horocycleFlow (s n) 1)) •
          UpperHalfPlane.I = UpperHalfPlane.I := by
      have hw_act : geodesicFlow (t n) (horocycleFlow (s n) 1) • UpperHalfPlane.I = w n := by
        apply UpperHalfPlane.coe_injective
        rw [geodesicFlow_def, horocycleFlow_def, mul_smul, one_mul, upperRightHom_smul,
          UpperHalfPlane.coe_vadd, UpperHalfPlane.pslMk_smul,
          TauCeti.UpperHalfPlane.coe_dilation_smul, UpperHalfPlane.coe_I]
        dsimp [s, t]
        rw [Real.exp_log (w n).im_pos, ← UpperHalfPlane.coe_re,
          ← UpperHalfPlane.coe_im, Complex.re_add_im]
      rw [mul_smul, hw_act]
      dsimp [w]
      rw [smul_inv_smul]
    choose θ hθ using fun n ↦
      Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I (hfixI n)
    have hcomp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ) 1) :=
      (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
    obtain ⟨⟨c_star, s_star⟩, _, φ, hφ_mono, hcs_lim⟩ := hcomp.tendsto_subseq
      (x := fun n ↦ (Real.cos (θ n), Real.sin (θ n))) fun n ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        Real.abs_cos_le_one, Real.abs_sin_le_one]
    have hc_lim : Tendsto (fun k ↦ Real.cos (θ (φ k))) atTop (𝓝 c_star) :=
      (continuous_fst.tendsto _).comp hcs_lim
    have hs_lim : Tendsto (fun k ↦ Real.sin (θ (φ k))) atTop (𝓝 s_star) :=
      (continuous_snd.tendsto _).comp hcs_lim
    have hcs_sq : c_star ^ 2 + s_star ^ 2 = 1 := by
      have h1 : Tendsto (fun k ↦ Real.cos (θ (φ k)) ^ 2 + Real.sin (θ (φ k)) ^ 2) atTop
          (𝓝 (c_star ^ 2 + s_star ^ 2)) := (hc_lim.pow 2).add (hs_lim.pow 2)
      simp_rw [Real.cos_sq_add_sin_sq] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    let R_star : SL(2, ℝ) := ⟨!![c_star, s_star; -s_star, c_star], by
      simp [Matrix.det_fin_two]
      linarith⟩
    let g_star : PSL(2, ℝ) := (R_star : PSL(2, ℝ))
    have hrot_lim :
        Tendsto (fun k ↦ ((Matrix.SpecialLinearGroup.rotation (θ (φ k)) : SL(2, ℝ)) : PSL(2, ℝ)))
          atTop (𝓝 g_star) := by
      let rotMat : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦ !![p.1, p.2; -p.2, p.1]
      have hrotMat_cont : Continuous rotMat := by
        refine continuous_matrix fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp only [rotMat, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] <;>
          fun_prop
      have hmat : Tendsto
          (fun k ↦ (Matrix.SpecialLinearGroup.rotation (θ (φ k)) : Matrix (Fin 2) (Fin 2) ℝ))
          atTop (𝓝 (R_star : Matrix (Fin 2) (Fin 2) ℝ)) := by
        have h1 := (hrotMat_cont.tendsto (c_star, s_star)).comp hcs_lim
        have h2 : rotMat (c_star, s_star) = (R_star : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [rotMat, R_star]
        rw [h2] at h1
        refine h1.congr fun k ↦ ?_
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [rotMat, Matrix.SpecialLinearGroup.coe_rotation]
      have hsl : Tendsto (fun k ↦ Matrix.SpecialLinearGroup.rotation (θ (φ k))) atTop (𝓝 R_star) :=
        ({ eq_induced := rfl } :
          Topology.IsInducing
            (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ)).tendsto_nhds_iff.mpr
          hmat
      exact (continuous_quot_mk.tendsto R_star).comp hsl
    obtain ⟨h₀, σ₀, ℓ, hℓ, hh₀⟩ := exists_hyperbolic_of_isNonElementary Γ hne
    have hex_hyp : ∃ (h : Γ) (σ : PSL(2, ℝ)),
        (h : PSL(2, ℝ)) = σ * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ ∧
        σ • (∞ : OnePoint ℝ) ≠ g_star • (∞ : OnePoint ℝ) := by
      by_cases hne1 : σ₀ • (∞ : OnePoint ℝ) ≠ g_star • (∞ : OnePoint ℝ)
      · exact ⟨h₀, σ₀, hh₀, hne1⟩
      · push Not at hne1
        refine ⟨h₀⁻¹, σ₀ * TauCeti.pslS, ?_, ?_⟩
        · rw [Subgroup.coe_inv, hh₀, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
            ← QuotientGroup.mk_inv, dilation_inv]
          have hS_conj : TauCeti.pslS * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
              TauCeti.pslS⁻¹ = ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by
            apply eq_of_smul_eq_smul (α := ℍ)
            intro z
            apply UpperHalfPlane.coe_injective
            rw [mul_smul, mul_smul, TauCeti.pslS_inv, TauCeti.UpperHalfPlane.pslS_smul,
              ModularGroup.coe_S_smul, UpperHalfPlane.pslMk_smul,
              TauCeti.UpperHalfPlane.coe_dilation_smul, TauCeti.UpperHalfPlane.pslS_smul,
              ModularGroup.coe_S_smul, UpperHalfPlane.pslMk_smul,
              TauCeti.UpperHalfPlane.coe_dilation_smul, Real.exp_neg]
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos ℓ).ne']
          have hS2 : TauCeti.pslS * TauCeti.pslS = 1 := by
            conv_lhs => rhs; rw [← TauCeti.pslS_inv]
            rw [mul_inv_cancel]
          calc σ₀ * (((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ₀⁻¹)
              = σ₀ * (TauCeti.pslS * TauCeti.pslS) * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  (TauCeti.pslS * TauCeti.pslS) * σ₀⁻¹ := by
                rw [hS2, mul_one, mul_one]
                simp only [mul_assoc]
            _ = (σ₀ * TauCeti.pslS) * (TauCeti.pslS * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  TauCeti.pslS⁻¹) * (σ₀ * TauCeti.pslS)⁻¹ := by
                rw [_root_.mul_inv_rev, TauCeti.pslS_inv]
                simp only [mul_assoc]
            _ = (σ₀ * TauCeti.pslS) * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) *
                  (σ₀ * TauCeti.pslS)⁻¹ := by rw [hS_conj]
        · rw [← hne1, mul_smul, TauCeti.UpperHalfPlane.pslS_smul_infty]
          intro h0
          have h1 := congrArg (fun p : OnePoint ℝ ↦ σ₀⁻¹ • p) h0
          simp only [inv_smul_smul] at h1
          exact OnePoint.coe_ne_infty 0 h1
    obtain ⟨h, σ, hh_eq, hσ_ne⟩ := hex_hyp
    let w₀ : PSL(2, ℝ) := σ * TauCeti.pslS
    have hw₀_lim : w₀ • (∞ : OnePoint ℝ) ∈ limitSet Γ := by
      have hw₀_eq : w₀ • (∞ : OnePoint ℝ) = σ • ((0 : ℝ) : OnePoint ℝ) := by
        dsimp [w₀]
        rw [mul_smul, TauCeti.UpperHalfPlane.pslS_smul_infty]
      rw [hw₀_eq]
      let z₀ : ℍ := σ⁻¹ • UpperHalfPlane.I
      have hlim_z : Tendsto
          (fun n : ℕ ↦ upperHalfPlaneToSphere (((h⁻¹ ^ n : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I))
          atTop (𝓝 (boundaryPointToSphere (σ • ((0 : ℝ) : OnePoint ℝ)))) := by
        refine (tendsto_upperHalfPlaneToSphere_smul σ
          (z := fun n : ℕ ↦ ((dilation (-((n : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) • z₀)
          ?_).congr fun n ↦ ?_
        · have hz_re : Tendsto (fun n : ℕ ↦
              (((dilation (-((n : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) • z₀).re)
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * ℓ)) * z₀.re) atTop (𝓝 0) := by
              have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * ℓ))) atTop (𝓝 0) :=
                Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
                  (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ))
              simpa using h2.mul_const z₀.re
            refine h1.congr fun n ↦ ?_
            rw [← UpperHalfPlane.coe_re (z := _ • z₀), UpperHalfPlane.pslMk_smul,
              TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rfl
          have hz_im : Tendsto (fun n : ℕ ↦
              (((dilation (-((n : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) • z₀).im)
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * ℓ)) * z₀.im) atTop (𝓝 0) := by
              have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * ℓ))) atTop (𝓝 0) :=
                Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
                  (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ))
              simpa using h2.mul_const z₀.im
            refine h1.congr fun n ↦ ?_
            rw [← UpperHalfPlane.coe_im (z := _ • z₀), UpperHalfPlane.pslMk_smul,
              TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            rfl
          have h1 : Tendsto (fun n : ℕ ↦
              ((((dilation (-((n : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) • z₀ : ℍ) : OnePoint ℂ))
              atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
            have h3 := hz_re.ofReal.add (hz_im.ofReal.mul (tendsto_const_nhds (x := Complex.I)))
            have h0 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (0 : ℂ) := by simp
            rw [h0] at h3
            have h2 := (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp h3
            refine h2.congr fun n ↦ ?_
            dsimp only [Function.comp_apply]
            congr 1
            exact Complex.re_add_im _
          refine h1.congr fun n ↦ ?_
          rw [upperHalfPlaneToSphere_def]
        · have hh_inv_pow :
              ((h⁻¹ ^ n : Γ) : PSL(2, ℝ)) =
                σ * ((dilation (-((n : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
            simp only [Subgroup.coe_pow, Subgroup.coe_inv]
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ, ih, hh_eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
                ← QuotientGroup.mk_inv, dilation_inv]
              have h2 : (σ * ((dilation (-((n : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) *
                  (σ * (((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)) =
                  σ * (((dilation (-((n : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                    ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) * σ⁻¹ := by group
              rw [h2, ← QuotientGroup.mk_mul, ← dilation_add]
              congr 3
              push_cast
              ring_nf
          rw [hh_inv_pow, mul_smul, mul_smul]
      have hsub : boundaryPointToSphere (σ • ((0 : ℝ) : OnePoint ℝ)) ∈
          closure (orbitPointSet Γ) \ orbitPointSet Γ :=
        ⟨(isClosed_closure (s := orbitPointSet Γ)).isSeqClosed
          (fun n : ℕ ↦ subset_closure ⟨h⁻¹ ^ n, rfl⟩) hlim_z,
          boundaryPointToSphere_notMem_orbitPointSet Γ (σ • ((0 : ℝ) : OnePoint ℝ))⟩
      rw [← boundaryPointToSphere_image_limitSet_eq] at hsub
      obtain ⟨q, hq_lim, hq_eq⟩ := hsub
      exact (boundaryPointToSphere_injective hq_eq) ▸ hq_lim
    -- Step A: `∃ T₀ : ℝ, unitTangentProj Γ (w₀ * dilation T₀) ∈ closure (horocycleOrbit Γ 1)`
    let F : Set (UnitTangentSurface Γ) := closure (horocycleOrbit Γ (unitTangentProj Γ 1))
    let E : Set ℝ := {r : ℝ |
      unitTangentProj Γ (w₀ * ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))) ∈ F}
    have hE_closed : IsClosed E := by
      have hdil_cont : Continuous (fun r : ℝ ↦ ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))) := by
        refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _)
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.SpecialLinearGroup.coe_dilation,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] <;>
          fun_prop
      exact isClosed_closure.preimage
        ((continuous_unitTangentProj Γ).comp (continuous_const.mul hdil_cont))
    have hE_sub_ell : ∀ r ∈ E, r - ℓ ∈ E := by
      intro r hr
      dsimp [E] at hr ⊢
      have hact : (h : PSL(2, ℝ)) * (w₀ * ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))) =
          w₀ * ((dilation (r - ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        have hS_conj : TauCeti.pslS * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS⁻¹ =
            ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          apply eq_of_smul_eq_smul (α := ℍ)
          intro z
          apply UpperHalfPlane.coe_injective
          rw [mul_smul, mul_smul, TauCeti.pslS_inv, TauCeti.UpperHalfPlane.pslS_smul,
            ModularGroup.coe_S_smul, UpperHalfPlane.pslMk_smul,
            TauCeti.UpperHalfPlane.coe_dilation_smul, TauCeti.UpperHalfPlane.pslS_smul,
            ModularGroup.coe_S_smul, UpperHalfPlane.pslMk_smul,
            TauCeti.UpperHalfPlane.coe_dilation_smul, Real.exp_neg]
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos ℓ).ne']
        calc (h : PSL(2, ℝ)) * (w₀ * ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)))
            = σ * (((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS) *
                ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)) := by
              rw [hh_eq]
              dsimp [w₀]
              group
          _ = σ * (TauCeti.pslS * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) *
                ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)) := by
              have h1 : ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS =
                  TauCeti.pslS * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                have hS2 : TauCeti.pslS * TauCeti.pslS = 1 := by
                  conv_lhs => rhs; rw [← TauCeti.pslS_inv]
                  rw [mul_inv_cancel]
                calc ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS
                    = (TauCeti.pslS * TauCeti.pslS) * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) *
                        TauCeti.pslS := by rw [hS2, one_mul]
                  _ = TauCeti.pslS * (TauCeti.pslS * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) *
                        TauCeti.pslS⁻¹) := by
                      rw [TauCeti.pslS_inv]
                      group
                  _ = TauCeti.pslS * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                      rw [hS_conj]
              rw [h1]
          _ = w₀ * ((dilation (r - ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
              dsimp [w₀]
              simp only [mul_assoc]
              rw [← QuotientGroup.mk_mul, ← dilation_add, neg_add_eq_sub]
      rw [← hact, unitTangentProj_smul]
      exact hr
    have hE_sub_nat_ell (n : ℕ) {r : ℝ} (hr : r ∈ E) : r - (n : ℝ) * ℓ ∈ E := by
      induction n with
      | zero => simpa using hr
      | succ n ih =>
        push_cast
        have h1 : r - ((n : ℝ) + 1) * ℓ = (r - (n : ℝ) * ℓ) - ℓ := by ring
        rw [h1]
        exact hE_sub_ell _ ih
    have hE_nonempty : E.Nonempty := by
      let ξ_seq : ℕ → OnePoint ℝ := fun k ↦
        ((Matrix.SpecialLinearGroup.rotation (θ (φ k)) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ •
          (σ • (∞ : OnePoint ℝ))
      have hξ_lim : Tendsto ξ_seq atTop (𝓝 (g_star⁻¹ • (σ • (∞ : OnePoint ℝ)))) :=
        (continuous_inv.tendsto g_star |>.comp hrot_lim).smul tendsto_const_nhds
      have hne_inf_lim : g_star⁻¹ • (σ • (∞ : OnePoint ℝ)) ≠ ∞ := by
        intro hinf
        apply hσ_ne
        have h2 := congrArg (fun p : OnePoint ℝ ↦ g_star • p) hinf
        simpa [smul_inv_smul] using h2
      obtain ⟨r_star, hr_star⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf_lim
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
        (hξ_lim.eventually (isOpen_ne.mem_nhds hne_inf_lim))
      let ψ₁ : ℕ → ℕ := fun k ↦ φ (k + K₁)
      have hψ₁_mono : StrictMono ψ₁ := hφ_mono.comp fun _ _ hab ↦ Nat.add_lt_add_right hab K₁
      have hex_y (k : ℕ) : ∃ y : ℝ, (y : OnePoint ℝ) = ξ_seq (k + K₁) :=
        OnePoint.ne_infty_iff_exists.mp (hK₁ (k + K₁) (Nat.le_add_left K₁ k))
      choose y_seq hy_seq using hex_y
      have hy_lim : Tendsto y_seq atTop (𝓝 r_star) := by
        have h1 : Tendsto (fun k ↦ (y_seq k : OnePoint ℝ)) atTop (𝓝 (r_star : OnePoint ℝ)) := by
          rw [hr_star]
          exact (hξ_lim.comp (tendsto_add_atTop_nat K₁)).congr fun k ↦ (hy_seq k).symm
        rw [OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap]
        exact tendsto_comap_iff.mpr h1
      let q_k : ℕ → PSL(2, ℝ) := fun k ↦
        σ⁻¹ * ((Matrix.SpecialLinearGroup.rotation (θ (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ)) *
          upperRightHom (y_seq k)
      have hqk_fix (k : ℕ) : (q_k k * TauCeti.pslS) • (∞ : OnePoint ℝ) = ∞ := by
        rw [mul_smul, TauCeti.UpperHalfPlane.pslS_smul_infty]
        dsimp [q_k, ψ₁]
        rw [mul_smul, mul_smul, upperRightHom_smul_coe, zero_add, hy_seq k]
        dsimp [ξ_seq]
        rw [smul_inv_smul, inv_smul_smul]
      choose c_seq β_seq hqk_decomp using fun k ↦
        exists_eq_upperRightHom_mul_dilation (hqk_fix k)
      have hqk_lim : Tendsto q_k atTop
          (𝓝 (σ⁻¹ * g_star * upperRightHom r_star)) :=
        ((tendsto_const_nhds.mul (hrot_lim.comp (tendsto_add_atTop_nat K₁))).mul
          (Matrix.ProjectiveSpecialLinearGroup.continuous_upperRightHom.tendsto r_star |>.comp
            hy_lim))
      have hc_eq (k : ℕ) : c_seq k = ((q_k k * TauCeti.pslS) • UpperHalfPlane.I).re := by
        rw [← UpperHalfPlane.coe_re, hqk_decomp k, mul_smul, upperRightHom_smul,
          UpperHalfPlane.coe_vadd, UpperHalfPlane.pslMk_smul,
          TauCeti.UpperHalfPlane.coe_dilation_smul, UpperHalfPlane.coe_I]
        simp
      have hβ_eq (k : ℕ) :
          β_seq k = Real.log (((q_k k * TauCeti.pslS) • UpperHalfPlane.I).im) := by
        rw [← UpperHalfPlane.coe_im, hqk_decomp k, mul_smul, upperRightHom_smul,
          UpperHalfPlane.coe_vadd, UpperHalfPlane.pslMk_smul,
          TauCeti.UpperHalfPlane.coe_dilation_smul, UpperHalfPlane.coe_I]
        simp [Complex.exp_ofReal_re]
      have hqkI_lim : Tendsto (fun k ↦ (q_k k * TauCeti.pslS) • UpperHalfPlane.I) atTop
          (𝓝 ((σ⁻¹ * g_star * upperRightHom r_star * TauCeti.pslS) • UpperHalfPlane.I)) :=
        (hqk_lim.mul tendsto_const_nhds).smul tendsto_const_nhds
      have hc_lim' : Tendsto c_seq atTop
          (𝓝 (((σ⁻¹ * g_star * upperRightHom r_star * TauCeti.pslS) • UpperHalfPlane.I).re)) :=
        ((UpperHalfPlane.continuous_re.tendsto _).comp hqkI_lim).congr fun k ↦ (hc_eq k).symm
      have hβ_lim' : Tendsto β_seq atTop
          (𝓝 (Real.log
            (((σ⁻¹ * g_star * upperRightHom r_star * TauCeti.pslS) • UpperHalfPlane.I).im))) :=
        ((Real.continuousOn_log.continuousAt
          (compl_singleton_mem_nhds
            ((σ⁻¹ * g_star * upperRightHom r_star * TauCeti.pslS) •
              UpperHalfPlane.I).im_pos.ne')).tendsto.comp
          ((UpperHalfPlane.continuous_im.tendsto _).comp hqkI_lim)).congr fun k ↦ (hβ_eq k).symm
      let T_k : ℕ → ℝ := fun k ↦ t (ψ₁ k) + β_seq k
      have hT_top : Tendsto T_k atTop atTop :=
        (ht_top.comp hψ₁_mono.tendsto_atTop).atTop_add hβ_lim'
      let m : ℕ → ℤ := fun k ↦ ⌊T_k k / ℓ⌋
      let τ : ℕ → ℝ := fun k ↦ T_k k - (m k : ℝ) * ℓ
      have hτ_mem (k : ℕ) : τ k ∈ Set.Icc (0 : ℝ) ℓ := by
        have h1 : (m k : ℝ) * ℓ ≤ T_k k := (le_div_iff₀ hℓ).mp (Int.floor_le _)
        have h2 : T_k k < ((m k : ℝ) + 1) * ℓ := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one _)
        exact ⟨by linarith, by linarith⟩
      obtain ⟨τ_star, _, ψ₂, hψ₂_mono, hτ_lim⟩ := isCompact_Icc.tendsto_subseq hτ_mem
      have hm_top : Tendsto (fun j ↦ (m (ψ₂ j) : ℝ)) atTop atTop := by
        rw [tendsto_atTop]
        intro R
        filter_upwards [tendsto_atTop.mp (hT_top.comp hψ₂_mono.tendsto_atTop) ((R + 1) * ℓ)]
          with j hj
        dsimp only [Function.comp_apply] at hj
        have h1 : (m (ψ₂ j) : ℝ) * ℓ = T_k (ψ₂ j) - τ (ψ₂ j) := by
          dsimp [τ]
          ring
        have h2 : τ (ψ₂ j) ≤ ℓ := (hτ_mem (ψ₂ j)).2
        have h3 : (R + 1) * ℓ = R * ℓ + ℓ := by ring
        nlinarith
      let S_seq : ℕ → ℝ := fun j ↦ s (ψ₁ (ψ₂ j)) + Real.exp (t (ψ₁ (ψ₂ j))) * y_seq (ψ₂ j)
      let g_seq : ℕ → Γ := fun j ↦ (h ^ (-(m (ψ₂ j)))) * γ (ψ₁ (ψ₂ j))
      have hh_zpow (n : ℤ) :
          ((h ^ n : Γ) : PSL(2, ℝ)) =
            σ * ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
        simp only [Subgroup.coe_zpow]
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [_root_.zpow_add_one, ih, hh_eq]
          push_cast
          rw [add_mul, one_mul]
          have h2 : (σ * ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) *
              (σ * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) =
              σ * (((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))) * σ⁻¹ := by group
          rw [h2, ← QuotientGroup.mk_mul, ← dilation_add]
        | pred n ih =>
          rw [_root_.zpow_sub_one, ih, hh_eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
            ← QuotientGroup.mk_inv, dilation_inv]
          have h2 : (σ * ((dilation (((-(n : ℕ) : ℤ) : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) *
              (σ * (((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)) =
              σ * (((dilation (((-(n : ℕ) : ℤ) : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) * σ⁻¹ := by group
          rw [h2, ← QuotientGroup.mk_mul, ← dilation_add]
          congr 3
          push_cast
          ring_nf
      have hS_conj (x : ℝ) :
          TauCeti.pslS * ((dilation x : SL(2, ℝ)) : PSL(2, ℝ)) =
            ((dilation (-x) : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS := by
        apply eq_of_smul_eq_smul (α := ℍ)
        intro z
        apply UpperHalfPlane.coe_injective
        rw [mul_smul, mul_smul, TauCeti.UpperHalfPlane.pslS_smul, ModularGroup.coe_S_smul,
          UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.coe_dilation_smul,
          TauCeti.UpperHalfPlane.pslS_smul, UpperHalfPlane.pslMk_smul,
          TauCeti.UpperHalfPlane.coe_dilation_smul, ModularGroup.coe_S_smul, Real.exp_neg]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne']
      have hprod_j (j : ℕ) :
          (g_seq j : PSL(2, ℝ)) * horocycleFlow (S_seq j) 1 =
            σ * upperRightHom (Real.exp (-((m (ψ₂ j) : ℝ) * ℓ)) * c_seq (ψ₂ j)) *
              TauCeti.pslS *
              ((dilation (-τ (ψ₂ j)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        let k := ψ₂ j
        have hstep1 :
            (γ (ψ₁ k) : PSL(2, ℝ)) * geodesicFlow (t (ψ₁ k)) (horocycleFlow (S_seq j) 1) =
              σ * q_k k := by
          have ha1 : horocycleFlow (S_seq j) 1 =
              horocycleFlow (Real.exp (t (ψ₁ k)) * y_seq k) (horocycleFlow (s (ψ₁ k)) 1) := by
            dsimp [S_seq, k]
            rw [horocycleFlow_add]
          have ha2 : geodesicFlow (t (ψ₁ k)) (horocycleFlow (S_seq j) 1) =
              horocycleFlow (y_seq k) (geodesicFlow (t (ψ₁ k)) (horocycleFlow (s (ψ₁ k)) 1)) := by
            rw [ha1, geodesicFlow_horocycleFlow, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
              Real.exp_zero, one_mul]
          rw [ha2, mul_horocycleFlow, hθ (ψ₁ k), horocycleFlow_def]
          dsimp [q_k]
          group
        have hstep2 :
            (γ (ψ₁ k) : PSL(2, ℝ)) * horocycleFlow (S_seq j) 1 =
              σ * upperRightHom (c_seq k) * ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ)) *
                TauCeti.pslS * ((dilation (-t (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          have h1 : (γ (ψ₁ k) : PSL(2, ℝ)) * horocycleFlow (S_seq j) 1 =
              ((γ (ψ₁ k) : PSL(2, ℝ)) * geodesicFlow (t (ψ₁ k)) (horocycleFlow (S_seq j) 1)) *
                ((dilation (-t (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
            rw [geodesicFlow_def, ← mul_assoc, mul_assoc ((γ (ψ₁ k) : PSL(2, ℝ)) * _),
              ← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel,
              Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one]
          have hq : q_k k =
              upperRightHom (c_seq k) * ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ)) *
                TauCeti.pslS := by
            calc q_k k = (q_k k * TauCeti.pslS) * TauCeti.pslS := by
                  have hS2 : TauCeti.pslS * TauCeti.pslS = 1 := by
                    conv_lhs => rhs; rw [← TauCeti.pslS_inv]
                    rw [mul_inv_cancel]
                  rw [mul_assoc, hS2, mul_one]
              _ = upperRightHom (c_seq k) * ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ)) *
                    TauCeti.pslS := by rw [hqk_decomp k]
          rw [h1, hstep1, hq]
          simp only [mul_assoc]
        have hcomm :
            ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
              upperRightHom (c_seq k) *
              ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) =
              upperRightHom (Real.exp (-((m k : ℝ) * ℓ)) * c_seq k) := by
          have := geodesicFlow_horocycleFlow ((m k : ℝ) * ℓ) (c_seq k) 1
          simp only [geodesicFlow_def, horocycleFlow_def, one_mul] at this
          calc ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  upperRightHom (c_seq k) *
                  ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ))
              = ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  (upperRightHom (c_seq k) *
                    ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) := by
                  rw [mul_assoc]
            _ = ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  (((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                    upperRightHom (Real.exp (-((m k : ℝ) * ℓ)) * c_seq k)) := by
                  rw [this]
            _ = upperRightHom (Real.exp (-((m k : ℝ) * ℓ)) * c_seq k) := by
                  rw [← mul_assoc, ← QuotientGroup.mk_mul, ← dilation_add, neg_add_cancel,
                    Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, one_mul]
        dsimp [g_seq]
        simp only [mul_assoc]
        rw [hstep2]
        simp only [← mul_assoc]
        rw [← Subgroup.coe_zpow, hh_zpow (-(m k)), Int.cast_neg, neg_mul]
        have hdil_pair :
            ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ)) =
              ((dilation (β_seq k - (m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
            ← dilation_add, ← dilation_add, ← dilation_add]
          congr 2
          ring
        calc σ * ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ * σ *
                upperRightHom (c_seq k) * ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ)) *
                TauCeti.pslS * ((dilation (-t (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ))
            = σ * (((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                upperRightHom (c_seq k) *
                ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) *
                (((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ))) *
                TauCeti.pslS * ((dilation (-t (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
              have hinv :
                  ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                    ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
                rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel,
                  Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
              calc σ * ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ * σ *
                      upperRightHom (c_seq k) * ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ)) *
                      TauCeti.pslS * ((dilation (-t (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ))
                  = σ * ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                      upperRightHom (c_seq k) * 1 *
                      ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ)) *
                      TauCeti.pslS * ((dilation (-t (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                    simp only [mul_assoc, inv_mul_cancel_left, mul_one]
                _ = σ * (((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                      upperRightHom (c_seq k) *
                      ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) *
                      (((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                        ((dilation (β_seq k) : SL(2, ℝ)) : PSL(2, ℝ))) *
                      TauCeti.pslS * ((dilation (-t (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                    rw [← hinv]
                    simp only [mul_assoc]
          _ = σ * upperRightHom (Real.exp (-((m k : ℝ) * ℓ)) * c_seq k) *
                ((dilation (β_seq k - (m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                TauCeti.pslS * ((dilation (-t (ψ₁ k)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
              rw [hcomm, hdil_pair]
              have hinv :
                  ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                    ((dilation (-((m k : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
                rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel,
                  Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
              simp only [mul_assoc]
              rw [← mul_assoc ((dilation ((m k : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)), hinv, one_mul]
          _ = σ * upperRightHom (Real.exp (-((m k : ℝ) * ℓ)) * c_seq k) *
                TauCeti.pslS *
                ((dilation (-τ k) : SL(2, ℝ)) : PSL(2, ℝ)) := by
              have hneg_b : β_seq k - (m k : ℝ) * ℓ = -(-(β_seq k - (m k : ℝ) * ℓ)) :=
                (neg_neg _).symm
              rw [mul_assoc (σ * upperRightHom _), hneg_b, ← hS_conj]
              simp only [mul_assoc]
              rw [← QuotientGroup.mk_mul, ← dilation_add]
              congr 2
              dsimp [τ, T_k]
              ring_nf
      have hdil_cont : Continuous (fun r : ℝ ↦ ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))) := by
        refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _)
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.SpecialLinearGroup.coe_dilation,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] <;>
          fun_prop
      have harg_zero : Tendsto
          (fun j ↦ Real.exp (-((m (ψ₂ j) : ℝ) * ℓ)) * c_seq (ψ₂ j)) atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun j ↦ Real.exp (-((m (ψ₂ j) : ℝ) * ℓ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hm_top.atTop_mul_const hℓ))
        simpa using hexp0.mul (hc_lim'.comp hψ₂_mono.tendsto_atTop)
      have hur0 : Tendsto
          (fun j ↦ upperRightHom (Real.exp (-((m (ψ₂ j) : ℝ) * ℓ)) * c_seq (ψ₂ j)))
          atTop (𝓝 1) := by
        have h1 :=
          (Matrix.ProjectiveSpecialLinearGroup.continuous_upperRightHom.tendsto 0).comp harg_zero
        rwa [AddChar.map_zero_eq_one] at h1
      have hdil_lim : Tendsto
          (fun j ↦ ((dilation (-τ (ψ₂ j)) : SL(2, ℝ)) : PSL(2, ℝ)))
          atTop (𝓝 ((dilation (-τ_star) : SL(2, ℝ)) : PSL(2, ℝ))) :=
        (hdil_cont.tendsto (-τ_star)).comp hτ_lim.neg
      have hlim1 : Tendsto
          (fun j ↦ (g_seq j : PSL(2, ℝ)) * horocycleFlow (S_seq j) 1)
          atTop (𝓝 (w₀ * ((dilation (-τ_star) : SL(2, ℝ)) : PSL(2, ℝ)))) := by
        have h1 :=
          (((tendsto_const_nhds (x := σ)).mul hur0).mul
            (tendsto_const_nhds (x := TauCeti.pslS))).mul
            hdil_lim
        have h2 : σ * 1 * TauCeti.pslS * ((dilation (-τ_star) : SL(2, ℝ)) : PSL(2, ℝ)) =
            w₀ * ((dilation (-τ_star) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          simp [w₀]
        rw [h2] at h1
        exact h1.congr fun j ↦ (hprod_j j).symm
      refine ⟨-τ_star, mem_closure_of_tendsto
        (((continuous_unitTangentProj Γ).tendsto _).comp hlim1)
        (Eventually.of_forall fun j ↦ ⟨S_seq j, ?_⟩)⟩
      dsimp only [Function.comp_apply]
      rw [unitTangentProj_smul, surfaceHorocycleFlow_unitTangentProj]
    -- Step C: shifting `E` by `2 * Real.log |A 1 1|`
    have hE_add_log : ∀ (η : conjSubgroup σ Γ) (A : SL(2, ℝ)),
        ((A : PSL(2, ℝ))) = (η : PSL(2, ℝ)) → A 1 1 ≠ 0 →
        ∀ r ∈ E, r + 2 * Real.log |A 1 1| ∈ E := by
      intro η A hA hd r hr
      let γ_η : Γ := ⟨σ * (η : PSL(2, ℝ)) * σ⁻¹, η.2⟩
      have hS_conj_m (m : ℕ) :
          ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
            upperRightHom (A 0 1 / A 1 1) * TauCeti.pslS =
            upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)) * TauCeti.pslS *
              ((dilation ((m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        have hcomm := geodesicFlow_horocycleFlow ((m : ℝ) * ℓ) (A 0 1 / A 1 1) 1
        simp only [geodesicFlow_def, horocycleFlow_def, one_mul] at hcomm
        have hcomm' :
            ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
              upperRightHom (A 0 1 / A 1 1) =
              upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)) *
                ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          calc ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  upperRightHom (A 0 1 / A 1 1)
              = ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  (upperRightHom (A 0 1 / A 1 1) *
                    ((dilation ((m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) *
                  ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                  rw [mul_assoc, mul_assoc (upperRightHom _), ← QuotientGroup.mk_mul,
                    ← dilation_add, add_neg_cancel, Matrix.SpecialLinearGroup.dilation_zero,
                    QuotientGroup.mk_one, mul_one]
            _ = upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)) *
                  ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                  rw [hcomm, ← mul_assoc, ← QuotientGroup.mk_mul,
                    ← dilation_add, neg_add_cancel, Matrix.SpecialLinearGroup.dilation_zero,
                    QuotientGroup.mk_one, one_mul]
        have hS_conj :
            ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS =
              TauCeti.pslS * ((dilation ((m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          apply eq_of_smul_eq_smul (α := ℍ)
          intro z
          apply UpperHalfPlane.coe_injective
          rw [mul_smul, mul_smul, TauCeti.UpperHalfPlane.pslS_smul,
            UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.coe_dilation_smul,
            ModularGroup.coe_S_smul, TauCeti.UpperHalfPlane.pslS_smul, ModularGroup.coe_S_smul,
            UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.coe_dilation_smul, Real.exp_neg]
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos ((m : ℝ) * ℓ)).ne']
        rw [hcomm', mul_assoc, hS_conj, ← mul_assoc]
      have hseq_mem (m : ℕ) :
          unitTangentProj Γ
            (σ * upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)) *
              TauCeti.pslS *
              ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ))) ∈ F := by
        let w' : ℝ := A 1 0 / A 1 1
        let s_m : ℝ := Real.exp (-(r - (m : ℝ) * ℓ)) * w'
        have hmem_m :
            unitTangentProj Γ
              (w₀ * ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                upperRightHom s_m) ∈ F := by
          have h1 := hE_sub_nat_ell m hr
          dsimp [E] at h1
          have h2 : surfaceHorocycleFlow Γ s_m
              (unitTangentProj Γ (w₀ * ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)))) ∈
              F := by
            have hsub : surfaceHorocycleFlow Γ s_m '' F ⊆ F := by
              have hcont : Continuous (surfaceHorocycleFlow Γ s_m) :=
                (continuous_surfaceHorocycleFlow Γ).comp (continuous_const.prodMk continuous_id)
              refine (image_closure_subset_closure_image hcont).trans (closure_mono ?_)
              rintro _ ⟨_, ⟨s₀, rfl⟩, rfl⟩
              exact ⟨s_m + s₀, by
                dsimp only
                rw [add_comm, surfaceHorocycleFlow_add]⟩
            exact hsub ⟨_, h1, rfl⟩
          rw [surfaceHorocycleFlow_unitTangentProj, horocycleFlow_def] at h2
          exact h2
        have hh_neg_pow :
            ((h⁻¹ ^ m : Γ) : PSL(2, ℝ)) =
              σ * ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
          clear s_m hmem_m
          simp only [Subgroup.coe_pow, Subgroup.coe_inv]
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, ih, hh_eq]
            have h1 : (σ * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)⁻¹ =
                σ * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
              rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
                ← QuotientGroup.mk_inv, dilation_inv]
              group
            rw [h1]
            have h2 : (σ * ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) *
                (σ * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) =
                σ * (((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) * σ⁻¹ := by group
            rw [h2, ← QuotientGroup.mk_mul, ← dilation_add]
            push_cast
            congr 3
            ring_nf
        have hact_eq :
            ((h⁻¹ ^ m * γ_η : Γ) : PSL(2, ℝ)) *
              (w₀ * ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                upperRightHom s_m) =
              σ * upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)) *
                TauCeti.pslS *
                ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          have hdil_u :
              ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom s_m =
                upperRightHom w' *
                  ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
            have h1 := geodesicFlow_horocycleFlow (r - (m : ℝ) * ℓ) w' 1
            simp only [geodesicFlow_def, horocycleFlow_def, one_mul] at h1
            exact h1.symm
          have hconj_w :
              w₀ * ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                upperRightHom s_m =
              σ * TauCeti.pslS * (upperRightHom w' *
                ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ))) := by
            dsimp [w₀]
            rw [mul_assoc (σ * TauCeti.pslS), hdil_u]
          calc ((h⁻¹ ^ m * γ_η : Γ) : PSL(2, ℝ)) *
                  (w₀ * ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                    upperRightHom s_m)
              = σ * ((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  (((A : PSL(2, ℝ))) * TauCeti.pslS * upperRightHom w') *
                  ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                rw [Subgroup.coe_mul, hh_neg_pow, hconj_w]
                dsimp [γ_η]
                rw [← hA]
                group
            _ = σ * (((dilation (-((m : ℝ) * ℓ)) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  upperRightHom (A 0 1 / A 1 1) * TauCeti.pslS) *
                  ((dilation (2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  ((dilation (r - (m : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                rw [sl2_mul_S_mul_upperRightHom A hd]
                group
            _ = σ * upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)) *
                  TauCeti.pslS *
                  ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                rw [hS_conj_m m]
                simp only [mul_assoc]
                rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← dilation_add, ← dilation_add]
                congr 2
                ring_nf
        rw [← hact_eq, unitTangentProj_smul]
        exact hmem_m
      have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ Real.exp (-((m : ℝ) * ℓ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ))
        simpa using h1.mul_const (A 0 1 / A 1 1)
      have hur0 : Tendsto
          (fun m : ℕ ↦ upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)))
          atTop (𝓝 1) := by
        have h1 :=
          (Matrix.ProjectiveSpecialLinearGroup.continuous_upperRightHom.tendsto 0).comp hexp0
        rwa [AddChar.map_zero_eq_one] at h1
      have hlim : Tendsto
          (fun m : ℕ ↦ unitTangentProj Γ
            (σ * upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)) *
              TauCeti.pslS *
              ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ))))
          atTop
          (𝓝 (unitTangentProj Γ
            (w₀ * ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ))))) := by
        have h1 : Tendsto
            (fun m : ℕ ↦ σ * upperRightHom (Real.exp (-((m : ℝ) * ℓ)) * (A 0 1 / A 1 1)) *
              TauCeti.pslS *
              ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ)))
            atTop (𝓝 (w₀ * ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ)))) := by
          have h2 :=
            (((tendsto_const_nhds (x := σ)).mul hur0).mul
              (tendsto_const_nhds (x := TauCeti.pslS))).mul
              (tendsto_const_nhds
                (x := ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ))))
          have h3 : σ * 1 * TauCeti.pslS *
              ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ)) =
              w₀ * ((dilation (r + 2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ)) := by
            simp [w₀]
          rwa [h3] at h2
        exact ((continuous_unitTangentProj Γ).tendsto _).comp h1
      exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall hseq_mem)
    -- Step D: combine `hE_add_log` on `η₀ * d_el^p * η₀` with `-ℓ` to deduce `E = univ`
    have hh_conj : ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ conjSubgroup σ Γ := by
      rw [mem_conjSubgroup_iff]
      have h1 : σ * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ = (h : PSL(2, ℝ)) := by
        rw [hh_eq]
      rw [h1]
      exact h.2
    obtain ⟨η₀, A₀, hA₀, hb₀, hc₀, hd₀, hbc_gt⟩ :=
      exists_good_conj_matrix_of_isNonElementary Γ hne σ ℓ hℓ hh_conj
    let d_el : conjSubgroup σ Γ := ⟨((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)), hh_conj⟩
    have hd_pow (p : ℕ) :
        ((d_el ^ p : conjSubgroup σ Γ) : PSL(2, ℝ)) =
          ((dilation ((p : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      simp only [Subgroup.coe_pow]
      induction p with
      | zero => simp
      | succ p ih =>
        rw [pow_succ, ih]
        dsimp [d_el]
        rw [← QuotientGroup.mk_mul, ← dilation_add]
        push_cast
        congr 2
        ring
    let M_p : ℕ → SL(2, ℝ) := fun p ↦ A₀ * dilation ((p : ℝ) * ℓ) * A₀
    have hM_p_mk (p : ℕ) : ((M_p p : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((η₀ * d_el ^ p * η₀ : conjSubgroup σ Γ) : PSL(2, ℝ)) := by
      simp only [Subgroup.coe_mul, hd_pow, ← hA₀, M_p, QuotientGroup.mk_mul]
    have hM_p_11 (p : ℕ) : M_p p 1 1 =
        A₀ 1 0 * A₀ 0 1 * Real.exp ((p : ℝ) * ℓ / 2) +
          A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ / 2)) := by
      simp [M_p, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hexp_p_top : Tendsto (fun p : ℕ ↦ Real.exp ((p : ℝ) * ℓ / 2)) atTop atTop := by
      refine Real.tendsto_exp_atTop.comp ?_
      have h1 : Tendsto (fun p : ℕ ↦ (p : ℝ) * (ℓ / 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hℓ)
      refine h1.congr fun p ↦ by ring
    have hexp_p_neg : Tendsto (fun p : ℕ ↦ Real.exp (-((p : ℝ) * ℓ / 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      have h1 : Tendsto (fun p : ℕ ↦ (p : ℝ) * (ℓ / 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hℓ)
      refine h1.congr fun p ↦ by ring
    let C_star : ℝ := 2 * Real.log |A₀ 0 1 * A₀ 1 0|
    have hC_pos : 0 < C_star := mul_pos two_pos (Real.log_pos hbc_gt)
    let δ : ℕ → ℝ := fun p ↦ 2 * Real.log |M_p p 1 1| - (p : ℝ) * ℓ
    let ε : ℕ → ℝ := fun p ↦ δ p - C_star
    have hδ_shift : ∀ᶠ p in atTop, ∀ r ∈ E, r + δ p ∈ E := by
      have h11_top : Tendsto (fun p : ℕ ↦ |M_p p 1 1|) atTop atTop := by
        have hlead : Tendsto (fun p : ℕ ↦ |A₀ 1 0 * A₀ 0 1| * Real.exp ((p : ℝ) * ℓ / 2))
            atTop atTop := hexp_p_top.const_mul_atTop (abs_pos.mpr (mul_ne_zero hc₀ hb₀))
        have hrem : Tendsto (fun p : ℕ ↦ |A₀ 1 1 ^ 2| * Real.exp (-((p : ℝ) * ℓ / 2)))
            atTop (𝓝 0) := by
          have h0 := hexp_p_neg.const_mul |A₀ 1 1 ^ 2|
          rwa [mul_zero] at h0
        rw [tendsto_atTop] at hlead ⊢
        intro B
        filter_upwards [hlead (B + 1), hrem.eventually (Iio_mem_nhds zero_lt_one)] with p h1 h2
        have htri : |A₀ 1 0 * A₀ 0 1| * Real.exp ((p : ℝ) * ℓ / 2) -
            |A₀ 1 1 ^ 2| * Real.exp (-((p : ℝ) * ℓ / 2)) ≤ |M_p p 1 1| := by
          rw [hM_p_11 p]
          have hsub := abs_sub_abs_le_abs_sub
            (A₀ 1 0 * A₀ 0 1 * Real.exp ((p : ℝ) * ℓ / 2))
            (-(A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ / 2))))
          simp only [sub_neg_eq_add, abs_neg, abs_mul,
            abs_of_pos (Real.exp_pos _)] at hsub
          simpa [← abs_mul] using hsub
        linarith
      filter_upwards [h11_top.eventually (eventually_gt_atTop 1)] with p hp r hr
      have hd_ne : M_p p 1 1 ≠ 0 := abs_pos.mp (by linarith)
      have h1 := hE_add_log (η₀ * d_el ^ p * η₀) (M_p p) (hM_p_mk p) hd_ne r hr
      have h2 := hE_sub_nat_ell p h1
      have heq : r + δ p = r + 2 * Real.log |M_p p 1 1| - (p : ℝ) * ℓ := by
        dsimp [δ]
        ring
      rwa [heq]
    have hε_ne : ∀ᶠ p in atTop, ε p ≠ 0 := by
      have hexp_small : Tendsto (fun p : ℕ ↦ Real.exp (-((p : ℝ) * ℓ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ))
      filter_upwards [hexp_small.eventually
        (Iio_mem_nhds (div_pos (abs_pos.mpr (mul_ne_zero hb₀ hc₀)) (pow_pos (abs_pos.mpr hd₀) 2)))]
        with p hp hε0
      have hδ_eq : δ p = C_star := sub_eq_zero.mp hε0
      have hlog_eq : Real.log |M_p p 1 1| =
          Real.log (|A₀ 0 1 * A₀ 1 0| * Real.exp ((p : ℝ) * ℓ / 2)) := by
        dsimp [δ, C_star] at hδ_eq
        rw [Real.log_mul (abs_pos.mpr (mul_ne_zero hb₀ hc₀)).ne' (Real.exp_pos _).ne',
          Real.log_exp]
        linarith
      have habs_eq : |M_p p 1 1| = |A₀ 0 1 * A₀ 1 0| * Real.exp ((p : ℝ) * ℓ / 2) := by
        have hpos1 : 0 < |M_p p 1 1| := by
          by_contra h0
          simp only [not_lt, abs_nonpos_iff] at h0
          rw [h0, abs_zero, Real.log_zero,
            Real.log_mul (abs_pos.mpr (mul_ne_zero hb₀ hc₀)).ne' (Real.exp_pos _).ne',
            Real.log_exp] at hlog_eq
          have hpos2 := Real.log_pos hbc_gt
          rw [abs_mul] at hpos2
          have hpos3 : 0 < (p : ℝ) * ℓ / 2 := by
            by_cases hp0 : p = 0
            · subst hp0
              simp at hlog_eq
              linarith
            · exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)) hℓ) two_pos
          linarith
        exact Real.log_injOn_pos hpos1
          (mul_pos (abs_pos.mpr (mul_ne_zero hb₀ hc₀)) (Real.exp_pos _)) hlog_eq
      rw [hM_p_11 p, abs_mul (A₀ 0 1) (A₀ 1 0), mul_comm |A₀ 0 1| |A₀ 1 0|] at habs_eq
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) habs_eq
      simp only [sq_abs, mul_pow] at hsq
      have hexp_sq : Real.exp ((p : ℝ) * ℓ / 2) ^ 2 = Real.exp ((p : ℝ) * ℓ) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have hexp_neg_sq : Real.exp (-((p : ℝ) * ℓ / 2)) ^ 2 = Real.exp (-((p : ℝ) * ℓ)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have hexp_prod : Real.exp ((p : ℝ) * ℓ / 2) * Real.exp (-((p : ℝ) * ℓ / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hcancel :
          2 * (A₀ 1 0 * A₀ 0 1) * A₀ 1 1 ^ 2 +
            (A₀ 1 1 ^ 2) ^ 2 * Real.exp (-((p : ℝ) * ℓ)) = 0 := by
        have hexp_alg :
            (A₀ 1 0 * A₀ 0 1 * Real.exp ((p : ℝ) * ℓ / 2) +
              A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ / 2))) ^ 2 =
            (A₀ 1 0 * A₀ 0 1) ^ 2 * Real.exp ((p : ℝ) * ℓ / 2) ^ 2 +
              2 * (A₀ 1 0 * A₀ 0 1) * A₀ 1 1 ^ 2 *
                (Real.exp ((p : ℝ) * ℓ / 2) * Real.exp (-((p : ℝ) * ℓ / 2))) +
              (A₀ 1 1 ^ 2) ^ 2 * Real.exp (-((p : ℝ) * ℓ / 2)) ^ 2 := by ring
        rw [hexp_alg, hexp_sq, hexp_neg_sq, hexp_prod, mul_one] at hsq
        linarith
      have hbd_ne : 2 * (A₀ 1 0 * A₀ 0 1) + A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ)) ≠ 0 := by
        intro h0
        have h1 : |A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ))| = |2 * (A₀ 1 0 * A₀ 0 1)| := by
          have : A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ)) = -(2 * (A₀ 1 0 * A₀ 0 1)) := by
            linarith
          rw [this, abs_neg]
        rw [abs_mul, abs_sq, abs_of_pos (Real.exp_pos _), abs_mul, Nat.abs_ofNat,
          abs_mul (A₀ 1 0) (A₀ 0 1), mul_comm |A₀ 1 0| |A₀ 0 1|] at h1
        have h2 : |A₀ 1 1| ^ 2 * Real.exp (-((p : ℝ) * ℓ)) <
            |A₀ 1 1| ^ 2 * (|A₀ 0 1 * A₀ 1 0| / |A₀ 1 1| ^ 2) :=
          mul_lt_mul_of_pos_left hp (sq_pos_of_pos (abs_pos.mpr hd₀))
        rw [mul_div_cancel₀ _ (sq_pos_of_pos (abs_pos.mpr hd₀)).ne'] at h2
        rw [abs_mul, sq_abs] at h2
        have hpos_bc : 0 < |A₀ 0 1| * |A₀ 1 0| :=
          mul_pos (abs_pos.mpr hb₀) (abs_pos.mpr hc₀)
        linarith
      have hmul0 : A₀ 1 1 ^ 2 *
          (2 * (A₀ 1 0 * A₀ 0 1) + A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ))) = 0 := by
        calc A₀ 1 1 ^ 2 * (2 * (A₀ 1 0 * A₀ 0 1) + A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ)))
            = 2 * (A₀ 1 0 * A₀ 0 1) * A₀ 1 1 ^ 2 +
                (A₀ 1 1 ^ 2) ^ 2 * Real.exp (-((p : ℝ) * ℓ)) := by ring
          _ = 0 := hcancel
      exact mul_ne_zero (pow_ne_zero 2 hd₀) hbd_ne hmul0
    have hε_zero : Tendsto ε atTop (𝓝 0) := by
      have hquot : Tendsto
          (fun p : ℕ ↦ |A₀ 1 0 * A₀ 0 1 + A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ))|)
          atTop (𝓝 |A₀ 0 1 * A₀ 1 0|) := by
        have h1 : Tendsto (fun p : ℕ ↦ Real.exp (-((p : ℝ) * ℓ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ))
        have h2 := continuous_abs.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := A₀ 1 0 * A₀ 0 1)).add (h1.const_mul (A₀ 1 1 ^ 2)))
        simpa [Function.comp_def, mul_comm (A₀ 1 0) (A₀ 0 1)] using h2
      have hlog_quot :=
        (Real.continuousOn_log.continuousAt
          (compl_singleton_mem_nhds (abs_pos.mpr (mul_ne_zero hb₀ hc₀)).ne')).tendsto.comp hquot
      have hsub : Tendsto (fun p : ℕ ↦
          2 * Real.log |A₀ 1 0 * A₀ 0 1 + A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ))| - C_star)
          atTop (𝓝 0) := by
        simpa [C_star] using (hlog_quot.const_mul 2).sub_const C_star
      have h_ev_nz : ∀ᶠ p : ℕ in atTop,
          A₀ 1 0 * A₀ 0 1 + A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ)) ≠ 0 :=
        hquot.eventually_ne (abs_pos.mpr (mul_ne_zero hb₀ hc₀)).ne' |>.mono fun p hp h0 ↦ by
          simp [h0] at hp
      refine hsub.congr' ?_
      filter_upwards [h_ev_nz] with p hzero
      dsimp [ε, δ]
      congr 2
      have hM_fact : M_p p 1 1 =
          (A₀ 1 0 * A₀ 0 1 + A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ))) *
            Real.exp ((p : ℝ) * ℓ / 2) := by
        rw [hM_p_11 p]
        have hexp_split : Real.exp (-((p : ℝ) * ℓ)) * Real.exp ((p : ℝ) * ℓ / 2) =
            Real.exp (-((p : ℝ) * ℓ / 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc A₀ 1 0 * A₀ 0 1 * Real.exp ((p : ℝ) * ℓ / 2) +
                A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ / 2))
            = A₀ 1 0 * A₀ 0 1 * Real.exp ((p : ℝ) * ℓ / 2) +
                A₀ 1 1 ^ 2 * (Real.exp (-((p : ℝ) * ℓ)) * Real.exp ((p : ℝ) * ℓ / 2)) := by
              rw [hexp_split]
          _ = (A₀ 1 0 * A₀ 0 1 + A₀ 1 1 ^ 2 * Real.exp (-((p : ℝ) * ℓ))) *
                Real.exp ((p : ℝ) * ℓ / 2) := by ring
      rw [hM_fact, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.log_mul (abs_pos.mpr hzero).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hδ_shift.and (hε_ne.and
      (hε_zero.eventually (Metric.ball_mem_nhds 0 (half_pos hC_pos)))))
    let δ₀ : ℝ := δ P₀
    have hδ₀_pos : 0 < δ₀ := by
      have h1 := (hP₀ P₀ le_rfl).2.2
      rw [Real.dist_eq, sub_zero, abs_lt] at h1
      dsimp [δ₀, ε] at h1 ⊢
      linarith [h1.1]
    have hδ₀_shift : ∀ r ∈ E, r + δ₀ ∈ E := (hP₀ P₀ le_rfl).1
    have hE_add_nat_δ₀ (q : ℕ) {r : ℝ} (hr : r ∈ E) : r + (q : ℝ) * δ₀ ∈ E := by
      induction q with
      | zero => simpa using hr
      | succ q ih =>
        push_cast
        have h1 : r + ((q : ℝ) + 1) * δ₀ = (r + (q : ℝ) * δ₀) + δ₀ := by ring
        rw [h1]
        exact hδ₀_shift _ ih
    have hex_small_shift (n : ℕ) (hn : 0 < n) :
        ∃ s_n : ℝ, 0 < |s_n| ∧ |s_n| < 2 * ℓ / (n : ℝ) ∧ ∀ r ∈ E, r + s_n ∈ E := by
      let α_r : ℝ := C_star / ℓ
      let f_bin : ℕ → Fin n := fun k ↦
        ⟨min (⌊Int.fract ((k : ℝ) * α_r) * (n : ℝ)⌋₊) (n - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩
      obtain ⟨k₁, hk₁, k₂, hk₂, hne_k, hbin_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to
          (s := Finset.range (n + 1)) (t := (Finset.univ : Finset (Fin n)))
          (by simp) (fun k _ ↦ Finset.mem_univ _)
      wlog hlt_k : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ hk₂ k₁ hk₁ hne_k.symm hbin_eq.symm
          (lt_of_le_of_ne (not_lt.mp hlt_k) hne_k.symm)
      let k : ℕ := k₂ - k₁
      have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt_k
      let m : ℤ := ⌊(k₂ : ℝ) * α_r⌋ - ⌊(k₁ : ℝ) * α_r⌋
      have hfract_close :
          |Int.fract ((k₂ : ℝ) * α_r) - Int.fract ((k₁ : ℝ) * α_r)| ≤ 1 / (n : ℝ) := by
        have hval : (f_bin k₁).1 = (f_bin k₂).1 := congrArg Fin.val hbin_eq
        dsimp [f_bin] at hval
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hb1 : (⌊Int.fract ((k₁ : ℝ) * α_r) * (n : ℝ)⌋₊ : ℝ) ≤
            Int.fract ((k₁ : ℝ) * α_r) * (n : ℝ) :=
          Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hn_pos.le)
        have hb1' : Int.fract ((k₁ : ℝ) * α_r) * (n : ℝ) <
            (⌊Int.fract ((k₁ : ℝ) * α_r) * (n : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hb2 : (⌊Int.fract ((k₂ : ℝ) * α_r) * (n : ℝ)⌋₊ : ℝ) ≤
            Int.fract ((k₂ : ℝ) * α_r) * (n : ℝ) :=
          Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hn_pos.le)
        have hb2' : Int.fract ((k₂ : ℝ) * α_r) * (n : ℝ) <
            (⌊Int.fract ((k₂ : ℝ) * α_r) * (n : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hfl_eq :
            ⌊Int.fract ((k₁ : ℝ) * α_r) * (n : ℝ)⌋₊ = ⌊Int.fract ((k₂ : ℝ) * α_r) * (n : ℝ)⌋₊ := by
          have hlt1 : ⌊Int.fract ((k₁ : ℝ) * α_r) * (n : ℝ)⌋₊ ≤ n - 1 := by
            have : Int.fract ((k₁ : ℝ) * α_r) * (n : ℝ) < (n : ℝ) := by
              nlinarith [Int.fract_lt_one ((k₁ : ℝ) * α_r)]
            have hlt_n : ⌊Int.fract ((k₁ : ℝ) * α_r) * (n : ℝ)⌋₊ < n :=
              (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hn_pos.le)).mpr this
            omega
          have hlt2 : ⌊Int.fract ((k₂ : ℝ) * α_r) * (n : ℝ)⌋₊ ≤ n - 1 := by
            have : Int.fract ((k₂ : ℝ) * α_r) * (n : ℝ) < (n : ℝ) := by
              nlinarith [Int.fract_lt_one ((k₂ : ℝ) * α_r)]
            have hlt_n : ⌊Int.fract ((k₂ : ℝ) * α_r) * (n : ℝ)⌋₊ < n :=
              (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hn_pos.le)).mpr this
            omega
          rw [min_eq_left hlt1, min_eq_left hlt2] at hval
          exact hval
        rw [hfl_eq] at hb1 hb1'
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hn_pos]
          nlinarith
        · rw [le_div_iff₀ hn_pos]
          nlinarith
      have hlin_close : |(k : ℝ) * C_star - (m : ℝ) * ℓ| ≤ ℓ / (n : ℝ) := by
        have hk_cast : (k : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub hlt_k.le
        have hdiff : (k : ℝ) * α_r - (m : ℝ) =
            Int.fract ((k₂ : ℝ) * α_r) - Int.fract ((k₁ : ℝ) * α_r) := by
          dsimp [m]
          rw [hk_cast, Int.fract, Int.fract]
          push_cast
          ring
        have h1 : |(k : ℝ) * C_star - (m : ℝ) * ℓ| = |(k : ℝ) * α_r - (m : ℝ)| * ℓ := by
          dsimp [α_r]
          have : (k : ℝ) * C_star - (m : ℝ) * ℓ = ((k : ℝ) * (C_star / ℓ) - (m : ℝ)) * ℓ := by
            field_simp [hℓ.ne']
          rw [this, abs_mul, abs_of_pos hℓ]
        rw [h1, hdiff]
        have := mul_le_mul_of_nonneg_right hfract_close hℓ.le
        rwa [one_div_mul_eq_div] at this
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      let bound : ℝ := if (k : ℝ) * C_star - (m : ℝ) * ℓ = 0 then (ℓ / (n : ℝ)) / (k : ℝ)
        else (|(k : ℝ) * C_star - (m : ℝ) * ℓ| / 2) / (k : ℝ)
      have hbound_pos : 0 < bound := by
        dsimp [bound]
        split_ifs with hz
        · exact div_pos (div_pos hℓ hn_pos) hk_pos_r
        · exact div_pos (half_pos (abs_pos.mpr hz)) hk_pos_r
      obtain ⟨P₁, hP₁⟩ :=
        eventually_atTop.mp (hε_zero.eventually (Metric.ball_mem_nhds 0 hbound_pos))
      let p := max P₀ P₁
      have hp_ge0 : P₀ ≤ p := le_max_left P₀ P₁
      have hp_ge1 : P₁ ≤ p := le_max_right P₀ P₁
      have hε_small : |ε p| < bound := by
        have h1 := hP₁ p hp_ge1
        rwa [Real.dist_eq, sub_zero] at h1
      have hε_p_ne : ε p ≠ 0 := (hP₀ p hp_ge0).2.1
      let s_n : ℝ := (k : ℝ) * δ p - (m : ℝ) * ℓ
      have hs_eq : s_n = ((k : ℝ) * C_star - (m : ℝ) * ℓ) + (k : ℝ) * ε p := by
        dsimp [s_n, ε]
        ring
      have hs_shift : ∀ r ∈ E, r + s_n ∈ E := by
        intro r hr
        have hadd_k (j : ℕ) : r + (j : ℝ) * δ p ∈ E := by
          induction j with
          | zero => simpa using hr
          | succ j ih =>
            push_cast
            have h1 : r + ((j : ℝ) + 1) * δ p = (r + (j : ℝ) * δ p) + δ p := by ring
            rw [h1]
            exact (hP₀ p hp_ge0).1 _ ih
        have h1 := hadd_k k
        by_cases hm_nonneg : 0 ≤ m
        · obtain ⟨m_nat, hm_nat⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
          have h2 := hE_sub_nat_ell m_nat h1
          have h3 : r + s_n = r + (k : ℝ) * δ p - (m_nat : ℝ) * ℓ := by
            dsimp [s_n]
            rw [hm_nat]
            push_cast
            ring
          rwa [h3]
        · push Not at hm_nonneg
          have h2 : r + s_n = r + (k : ℝ) * δ p + ((-m : ℤ) : ℝ) * ℓ := by
            dsimp [s_n]
            push_cast
            ring
          exfalso
          have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_nonneg
          have hge_l : ℓ ≤ (k : ℝ) * C_star - (m : ℝ) * ℓ := by nlinarith [mul_pos hk_pos_r hC_pos]
          have habs_ge : ℓ ≤ |(k : ℝ) * C_star - (m : ℝ) * ℓ| :=
            le_trans hge_l (le_abs_self _)
          have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hdiv_le : ℓ / (n : ℝ) ≤ ℓ := div_le_self hℓ.le h1_le
          have hne_l : ℓ / (n : ℝ) < ℓ := by
            by_cases hn1 : n = 1
            · subst hn1
              simp only [Nat.cast_one, div_one] at hlin_close
              have hα_pos : 0 < α_r := div_pos hC_pos hℓ
              have hfl0 : (0 : ℤ) ≤ ⌊(k₂ : ℝ) * α_r⌋ :=
                Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hα_pos.le)
              have hfl1 : ⌊(k₁ : ℝ) * α_r⌋ = 0 := by
                rw [Finset.mem_range] at hk₁ hk₂
                have hk1_0 : k₁ = 0 := by omega
                simp [hk1_0]
              dsimp [m] at hm_nonneg
              linarith
            · have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
                exact_mod_cast Nat.lt_of_le_of_ne hn (Ne.symm hn1)
              exact div_lt_self hℓ hn_gt1
          linarith
      refine ⟨s_n, ?_, ?_, hs_shift⟩
      · by_cases hz : (k : ℝ) * C_star - (m : ℝ) * ℓ = 0
        · rw [hs_eq, hz, zero_add, abs_mul, abs_of_pos hk_pos_r]
          exact mul_pos hk_pos_r (abs_pos.mpr hε_p_ne)
        · rw [hs_eq]
          dsimp [bound] at hε_small
          simp only [hz, ↓reduceIte] at hε_small
          have hke : |(k : ℝ) * ε p| < |(k : ℝ) * C_star - (m : ℝ) * ℓ| / 2 := by
            rw [abs_mul, abs_of_pos hk_pos_r, mul_comm]
            exact (lt_div_iff₀ hk_pos_r).mp hε_small
          have htri := abs_sub_abs_le_abs_sub ((k : ℝ) * C_star - (m : ℝ) * ℓ) (-((k : ℝ) * ε p))
          simp only [sub_neg_eq_add, abs_neg] at htri
          linarith [abs_pos.mpr hz]
      · by_cases hz : (k : ℝ) * C_star - (m : ℝ) * ℓ = 0
        · rw [hs_eq, hz, zero_add, abs_mul, abs_of_pos hk_pos_r]
          dsimp [bound] at hε_small
          simp only [hz, ↓reduceIte] at hε_small
          have h1 : |ε p| * (k : ℝ) < ℓ / (n : ℝ) := (lt_div_iff₀ hk_pos_r).mp hε_small
          have h2 : ℓ / (n : ℝ) < 2 * ℓ / (n : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hn_pos
          linarith [mul_comm (k : ℝ) |ε p|]
        · rw [hs_eq]
          dsimp [bound] at hε_small
          simp only [hz, ↓reduceIte] at hε_small
          have hke : |(k : ℝ) * ε p| < |(k : ℝ) * C_star - (m : ℝ) * ℓ| / 2 := by
            rw [abs_mul, abs_of_pos hk_pos_r, mul_comm]
            exact (lt_div_iff₀ hk_pos_r).mp hε_small
          have htri := abs_add_le ((k : ℝ) * C_star - (m : ℝ) * ℓ) ((k : ℝ) * ε p)
          have h2 : 2 * ℓ / (n : ℝ) = 2 * (ℓ / (n : ℝ)) := by ring
          linarith [hlin_close, div_pos hℓ hn_pos]
    obtain ⟨T₀, hT₀⟩ := hE_nonempty
    have hE_univ : E = Set.univ := by
      ext x
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rw [← hE_closed.closure_eq, Metric.mem_closure_iff]
      intro ε_r hε_r
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * ℓ / ε_r)
      have hn_pos : 0 < n := by
        by_contra hn0
        simp only [not_lt, Nat.le_zero] at hn0
        subst hn0
        simp only [Nat.cast_zero] at hn
        have : 0 < 2 * ℓ / ε_r := div_pos (mul_pos two_pos hℓ) hε_r
        linarith
      obtain ⟨s_n, hs_pos, hs_lt, hs_shift⟩ := hex_small_shift n hn_pos
      have hs_lt_ε : |s_n| < ε_r := by
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have h1 : 2 * ℓ < (n : ℝ) * ε_r := (div_lt_iff₀ hε_r).mp hn
        have h2 : 2 * ℓ / (n : ℝ) < ε_r := by
          rw [div_lt_iff₀ hn_pos_r]
          linarith [mul_comm (n : ℝ) ε_r]
        linarith
      have hE_add_nat_s (r_cnt : ℕ) {r : ℝ} (hr : r ∈ E) : r + (r_cnt : ℝ) * s_n ∈ E := by
        induction r_cnt with
        | zero => simpa using hr
        | succ r_cnt ih =>
          push_cast
          have h1 : r + ((r_cnt : ℝ) + 1) * s_n = (r + (r_cnt : ℝ) * s_n) + s_n := by ring
          rw [h1]
          exact hs_shift _ ih
      rcases lt_or_gt_of_ne (abs_pos.mp hs_pos) with hs_neg | hs_gt0
      · -- `s_n < 0`: step down from `T₀ + q * δ₀`
        obtain ⟨q, hq⟩ := exists_nat_ge ((x - T₀) / δ₀)
        let base : ℝ := T₀ + (q : ℝ) * δ₀
        have hx_le_base : x ≤ base := by
          have h1 : x - T₀ ≤ (q : ℝ) * δ₀ := (div_le_iff₀ hδ₀_pos).mp hq
          dsimp [base]
          linarith
        have hneg_pos : 0 < -s_n := neg_pos.mpr hs_neg
        let r_cnt : ℕ := ⌊(base - x) / (-s_n)⌋₊
        have hr_le : (r_cnt : ℝ) * (-s_n) ≤ base - x :=
          (le_div_iff₀ hneg_pos).mp
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx_le_base) hneg_pos.le))
        have hr_gt : base - x < ((r_cnt : ℝ) + 1) * (-s_n) :=
          (div_lt_iff₀ hneg_pos).mp (Nat.lt_floor_add_one _)
        refine ⟨base + (r_cnt : ℝ) * s_n, hE_add_nat_s r_cnt (hE_add_nat_δ₀ q hT₀), ?_⟩
        rw [Real.dist_eq, abs_lt]
        have habs_eq : |s_n| = -s_n := abs_of_neg hs_neg
        refine ⟨by linarith, by linarith⟩
      · -- `0 < s_n`: step up from `T₀ - q * ℓ`
        obtain ⟨q, hq⟩ := exists_nat_ge ((T₀ - x) / ℓ)
        let base : ℝ := T₀ - (q : ℝ) * ℓ
        have hbase_le_x : base ≤ x := by
          have h1 : T₀ - x ≤ (q : ℝ) * ℓ := (div_le_iff₀ hℓ).mp hq
          dsimp [base]
          linarith
        let r_cnt : ℕ := ⌊(x - base) / s_n⌋₊
        have hr_le : (r_cnt : ℝ) * s_n ≤ x - base :=
          (le_div_iff₀ hs_gt0).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hbase_le_x) hs_gt0.le))
        have hr_gt : x - base < ((r_cnt : ℝ) + 1) * s_n :=
          (div_lt_iff₀ hs_gt0).mp (Nat.lt_floor_add_one _)
        refine ⟨base + (r_cnt : ℝ) * s_n, hE_add_nat_s r_cnt (hE_sub_nat_ell q hT₀), ?_⟩
        rw [Real.dist_eq, abs_lt]
        have habs_eq : |s_n| = s_n := abs_of_pos hs_gt0
        refine ⟨by linarith, by linarith⟩
    -- Finish via `closure_geodesic_horocycle_eq_nonWandering`
    rw [← closure_geodesic_horocycle_eq_nonWandering Γ hne hw₀_lim]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨t_target, s_target, rfl⟩
    rw [surfaceGeodesicFlow_surfaceHorocycleFlow]
    have hmem_t : unitTangentProj Γ (geodesicFlow t_target w₀) ∈ F := by
      have h1 : t_target ∈ E := hE_univ ▸ trivial
      dsimp [E] at h1
      rw [geodesicFlow_def]
      exact h1
    have hsub : surfaceHorocycleFlow Γ (Real.exp (-t_target) * s_target) '' F ⊆ F := by
      have hcont : Continuous (surfaceHorocycleFlow Γ (Real.exp (-t_target) * s_target)) :=
        (continuous_surfaceHorocycleFlow Γ).comp (continuous_const.prodMk continuous_id)
      refine (image_closure_subset_closure_image hcont).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨s₀, rfl⟩, rfl⟩
      exact ⟨Real.exp (-t_target) * s_target + s₀, by
        dsimp only
        rw [add_comm, surfaceHorocycleFlow_add]⟩
    exact hsub ⟨_, hmem_t, rfl⟩

private theorem isDenseHorocycleOrbit_one_iff (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hne : IsNonElementary Γ) :
    IsDenseHorocycleOrbit Γ (unitTangentProj Γ 1) ↔
      (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ := by
  classical
  have := continuousSMul_psl_onePoint
  refine ⟨fun hdense ↦ ?_, fun hh ↦ ?_⟩
  · have hlim : (∞ : OnePoint ℝ) ∈ limitSet Γ := by
      have h1 := (mem_nonWanderingHorocycle_iff Γ 1).mp hdense.1
      rwa [one_smul] at h1
    by_contra hnot
    obtain ⟨M, hM, hbound⟩ := (infty_notMem_horocyclicLimitSet_iff Γ hlim).mp hnot
    let t : ℝ := -Real.log (M + 1)
    let gv : PSL(2, ℝ) := geodesicFlow t 1
    have hv_nw : unitTangentProj Γ gv ∈ nonWanderingHorocycle Γ := by
      rw [mem_nonWanderingHorocycle_iff, geodesicFlow_smul_infty, one_smul]
      exact hlim
    rw [← hdense.2] at hv_nw
    obtain ⟨γ, _, h_bus⟩ := (mem_closure_horocycleOrbit_iff Γ rfl rfl).mp hv_nw
    have h_bus_eq (n : ℕ) :
        busemannCocycle ((1 : PSL(2, ℝ)) • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine 1 0) =
        -Real.log (((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I).im) := by
      rw [one_smul, geodesicLine_zero, one_smul, busemannCocycle_infty, UpperHalfPlane.I_im,
        one_div, Real.log_inv]
    have hv_bus_eq :
        busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gv 0) = t := by
      have h1 : gv • (∞ : OnePoint ℝ) = (1 : PSL(2, ℝ)) • (∞ : OnePoint ℝ) := by
        simp [gv, geodesicFlow_smul_infty]
      have h2 : UpperHalfPlane.I = geodesicLine (1 : PSL(2, ℝ)) 0 := by
        simp [geodesicLine_zero]
      have h3 : geodesicLine gv 0 = geodesicLine (1 : PSL(2, ℝ)) t := by
        simp [gv, geodesicLine_geodesicFlow_zero]
      rw [h1, h2, h3, busemannCocycle_geodesicLine]
    simp_rw [h_bus_eq, hv_bus_eq] at h_bus
    have hM1 : Real.exp (-t) = M + 1 := by
      dsimp [t]
      rw [neg_neg, Real.exp_log (by linarith)]
    have him_lim' : Tendsto (fun n ↦ (((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I).im))
        atTop (𝓝 (M + 1)) := by
      have hexp := (Real.continuous_exp.tendsto (-t)).comp h_bus.neg
      rw [hM1] at hexp
      refine hexp.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [neg_neg, Real.exp_log (((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I).im_pos)]
    obtain ⟨n, hn⟩ := eventually_atTop.mp (him_lim'.eventually (Ioi_mem_nhds (lt_add_one M)))
    have hb := hbound (γ n)⁻¹
    simp only [Subgroup.coe_inv] at hb
    have hn0 : M < ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I).im := hn n le_rfl
    linarith
  · exact ⟨(mem_nonWanderingHorocycle_iff Γ 1).mpr (by simpa using hh.1),
      closure_horocycleOrbit_one_eq_nonWandering Γ hne hh⟩

/-- **Dense horocycle orbits correspond to horocyclic limit points (Section 2.4)**: for a
non-elementary discrete subgroup `Γ ≤ PSL(2, ℝ)` and `g : PSL(2, ℝ)`,
`horocycleOrbit Γ (unitTangentProj Γ g)` is dense in `Ω_h` if and only if `g • ∞ ∈ Λ_h(Γ)`. -/
theorem isDenseHorocycleOrbit_iff (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hne : IsNonElementary Γ) (g : PSL(2, ℝ)) :
    IsDenseHorocycleOrbit Γ (unitTangentProj Γ g) ↔
      g • (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ := by
  have hΓg_disc : DiscreteTopology (conjSubgroup g Γ) := discreteTopology_conjSubgroup g Γ
  have hΓg_ne : IsNonElementary (conjSubgroup g Γ) := isNonElementary_conjSubgroup g hne
  rw [← isDenseHorocycleOrbit_conjSubgroup_iff g Γ,
    isDenseHorocycleOrbit_one_iff (conjSubgroup g Γ) hΓg_ne,
    infty_mem_horocyclicLimitSet_conjSubgroup_iff]

end Papers.arxiv_2512_13519
