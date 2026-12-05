module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.BacklundFirstAlgebra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gauss-Equation Preservation for the 1st-Kind Bäcklund Transformation

Gauss-equation (`\eqref{eq:1st_govern}`$_3$) preservation step (`thm_main2_1st_eq4`) in the
proof of Theorem 5.1 from Section 5 of Yoshiki Jikumaru,
*On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`).

## Main declarations

- `Papers.arxiv_2510_19284.thm_main2_1st_eq4`.

## Source correspondence

- `main.tex` (`\label{thm:main2_1st}`, `\eqref{eq:1st_govern}`$_3$).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2510_19284

/-- Preservation of equation 4 of `GoverningFirstKind` (Gauss compatibility equation) under the
1st-kind Bäcklund transformation. -/
theorem thm_main2_1st_eq4 {U : Set Plane2} {q_n m : ℝ}
    {h α ξ lam mu om phi chi p_fn q_fn : Plane2 → ℝ}
    (hU : IsOpen U) (hm : m ≠ 0)
    (hα : ContDiffOn ℝ 2 α U) (hξ : ContDiffOn ℝ 2 ξ U)
    (hlam : ContDiffOn ℝ 2 lam U) (hmu : ContDiffOn ℝ 2 mu U) (hom : ContDiffOn ℝ 2 om U)
    (hsinh_α : ∀ pt ∈ U, Real.sinh (α pt) ≠ 0)
    (hom_ne : ∀ pt ∈ U, om pt ≠ 0)
    (hnu_ne : ∀ pt ∈ U, backlundNu q_n (om pt) (phi pt) (chi pt) ≠ 0)
    (ht_pos : ∀ pt ∈ U, 0 < (q_n / 2) * (om pt / backlundNu q_n (om pt) (phi pt) (chi pt)) *
      Real.exp (-ξ pt) * (1 - backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) ^ 2))
    (ha_pos : ∀ pt ∈ U, 0 < Real.exp (-α pt) *
      ((1 - backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt)) /
        (1 + backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt))))
    (hsinh_α' : ∀ pt ∈ U,
      Real.sinh (backlundFirstKindAlpha (h pt) (α pt) (ξ pt) (om pt) (phi pt)) ≠ 0)
    (hp_fn : ∀ z, p_fn z = partialY α z + partialY ξ z * (Real.sinh (α z) / Real.cosh (α z)))
    (hq_fn : ∀ z, q_fn z = partialX α z + partialX ξ z * (Real.cosh (α z) / Real.sinh (α z)))
    (hgov : GoverningFirstKind U h α ξ)
    (hlax : ScalarLaxPair U q_n m p_fn q_fn
      (fun z ↦ Real.cosh (α z) + h z * Real.sinh (α z))
      (fun z ↦ Real.sinh (α z) + h z * Real.cosh (α z))
      (fun z ↦ (q_n / 2) * Real.exp (-ξ z) *
        ((1 + h z ^ 2) * Real.sinh (α z) + 2 * h z * Real.cosh (α z)))
      (fun z ↦ (q_n / 2) * Real.exp (-ξ z) *
        ((1 + h z ^ 2) * Real.cosh (α z) + 2 * h z * Real.sinh (α z)))
      (fun z ↦ Real.exp (ξ z) * Real.sinh (α z))
      (fun z ↦ Real.exp (ξ z) * Real.cosh (α z))
      lam mu om phi chi)
    (hinv : ∀ pt ∈ U, scalarLaxPairInvariant q_n m (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0)
    (h1_sub_t2_ne : ∀ z ∈ U, 1 - backlundFirstKindT (h z) (ξ z) (om z) (phi z) ^ 2 ≠ 0)
    (h1_add_t_ne : ∀ z ∈ U, 1 + backlundFirstKindT (h z) (ξ z) (om z) (phi z) ≠ 0)
    (h1_sub_t_ne : ∀ z ∈ U, 1 - backlundFirstKindT (h z) (ξ z) (om z) (phi z) ≠ 0)
    (hξ'_diff : ∀ z ∈ U, DifferentiableAt ℝ
      (fun w ↦ backlundFirstKindXi q_n (h w) (ξ w) (om w) (phi w) (chi w)) z)
    (hα'_diff : ∀ z ∈ U, DifferentiableAt ℝ
      (fun w ↦ backlundFirstKindAlpha (h w) (α w) (ξ w) (om w) (phi w)) z)
    (htx_eq : ∀ z ∈ U,
      let t := fun w ↦ backlundFirstKindT (h w) (ξ w) (om w) (phi w)
      partialX t z = (t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
        (lam z / om z) * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z)))
    (hty_eq : ∀ z ∈ U,
      let t := fun w ↦ backlundFirstKindT (h w) (ξ w) (om w) (phi w)
      partialY t z = (t z + Real.sinh (α z) / Real.cosh (α z)) * partialY ξ z -
        (mu z / om z) * Real.exp (ξ z) * (Real.sinh (α z) + t z * Real.cosh (α z)))
    (hxip_x_eq : ∀ z ∈ U,
      let t := fun w ↦ backlundFirstKindT (h w) (ξ w) (om w) (phi w)
      let ξ' := fun w ↦ backlundFirstKindXi q_n (h w) (ξ w) (om w) (phi w) (chi w)
      let α' := fun w ↦ backlundFirstKindAlpha (h w) (α w) (ξ w) (om w) (phi w)
      partialX ξ' z = (Real.exp (ξ z) * Real.sinh (α z) +
        Real.exp (ξ' z) * Real.sinh (α' z)) * (lam z / om z) -
        partialX ξ z - 2 * t z * partialX t z / (1 - t z ^ 2))
    (hxip_y_eq : ∀ z ∈ U,
      let t := fun w ↦ backlundFirstKindT (h w) (ξ w) (om w) (phi w)
      let ξ' := fun w ↦ backlundFirstKindXi q_n (h w) (ξ w) (om w) (phi w) (chi w)
      let α' := fun w ↦ backlundFirstKindAlpha (h w) (α w) (ξ w) (om w) (phi w)
      partialY ξ' z = (Real.exp (ξ z) * Real.cosh (α z) -
        Real.exp (ξ' z) * Real.cosh (α' z)) * (mu z / om z) -
        partialY ξ z - 2 * t z * partialY t z / (1 - t z ^ 2))
    (hap_x_eq : ∀ z ∈ U,
      let t := fun w ↦ backlundFirstKindT (h w) (ξ w) (om w) (phi w)
      let α' := fun w ↦ backlundFirstKindAlpha (h w) (α w) (ξ w) (om w) (phi w)
      partialX α' z = -partialX α z - 2 * partialX t z / (1 - t z ^ 2))
    (hap_y_eq : ∀ z ∈ U,
      let t := fun w ↦ backlundFirstKindT (h w) (ξ w) (om w) (phi w)
      let α' := fun w ↦ backlundFirstKindAlpha (h w) (α w) (ξ w) (om w) (phi w)
      partialY α' z = -partialY α z - 2 * partialY t z / (1 - t z ^ 2)) :
    let ξ' : Plane2 → ℝ := fun z ↦ backlundFirstKindXi q_n (h z) (ξ z) (om z) (phi z) (chi z)
    let α' : Plane2 → ℝ := fun z ↦ backlundFirstKindAlpha (h z) (α z) (ξ z) (om z) (phi z)
    ∀ pt ∈ U,
      partialX (fun z ↦ partialX α' z + partialX ξ' z * (Real.cosh (α' z) / Real.sinh (α' z))) pt +
        partialY
          (fun z ↦ partialY α' z + partialY ξ' z * (Real.sinh (α' z) / Real.cosh (α' z))) pt +
        Real.exp (2 * ξ' pt) * Real.sinh (α' pt) * Real.cosh (α' pt) = 0 := by
  dsimp only
  rw [GoverningFirstKind_def] at hgov
  rw [ScalarLaxPair_def] at hlax
  let t : Plane2 → ℝ := fun z ↦ backlundFirstKindT (h z) (ξ z) (om z) (phi z)
  let nu : Plane2 → ℝ := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
  let ξ' : Plane2 → ℝ := fun z ↦ backlundFirstKindXi q_n (h z) (ξ z) (om z) (phi z) (chi z)
  let α' : Plane2 → ℝ := fun z ↦ backlundFirstKindAlpha (h z) (α z) (ξ z) (om z) (phi z)
  let H₀_fn : Plane2 → ℝ := fun z ↦ Real.exp (ξ z) * Real.sinh (α z)
  let K₀_fn : Plane2 → ℝ := fun z ↦ Real.exp (ξ z) * Real.cosh (α z)
  let H₀'_fn : Plane2 → ℝ := fun z ↦ Real.exp (ξ' z) * Real.sinh (α' z)
  let K₀'n_fn : Plane2 → ℝ := fun z ↦ Real.exp (ξ' z) * Real.cosh (α' z)
  have hq'_id : ∀ z ∈ U,
      partialX α' z + partialX ξ' z * (Real.cosh (α' z) / Real.sinh (α' z)) =
        -q_fn z + (lam z / om z) * (K₀_fn z + K₀'n_fn z) := by
    intro z hz
    have hshz := hsinh_α z hz
    have hsh'z : Real.sinh (α' z) ≠ 0 := hsinh_α' z hz
    have homz := hom_ne z hz
    have h1t2z : 1 - t z ^ 2 ≠ 0 := h1_sub_t2_ne z hz
    obtain ⟨hsh'_rat, hch'_rat⟩ :=
      backlundFirstKind_sinh_cosh_alpha' (ha_pos z hz) (h1_add_t_ne z hz) (h1_sub_t_ne z hz)
    have hnum_ne : -(1 + t z ^ 2) * Real.sinh (α z) - 2 * t z * Real.cosh (α z) ≠ 0 := by
      intro h0; have hs := hsh'_rat; rw [h0, zero_div] at hs; exact hsh'z hs
    have hcoth' : Real.cosh (α' z) / Real.sinh (α' z) =
        ((1 + t z ^ 2) * Real.cosh (α z) + 2 * t z * Real.sinh (α z)) /
          (-(1 + t z ^ 2) * Real.sinh (α z) - 2 * t z * Real.cosh (α z)) := by
      rw [hsh'_rat, hch'_rat]; dsimp only [t] at h1t2z hnum_ne ⊢; field_simp [h1t2z, hnum_ne]
    rw [hap_x_eq z hz, hxip_x_eq z hz, htx_eq z hz, hq_fn z]
    dsimp only [K₀_fn, K₀'n_fn]
    have hex_term : Real.exp (ξ' z) * Real.sinh (α' z) * (lam z / om z) *
        (Real.cosh (α' z) / Real.sinh (α' z)) =
        Real.exp (ξ' z) * Real.cosh (α' z) * (lam z / om z) := by
      field_simp [hsh'z]
    have hsep : -partialX α z - 2 * ((t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
          lam z / om z * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z))) /
        (1 - t z ^ 2) +
        ((Real.exp (ξ z) * Real.sinh (α z) + Real.exp (ξ' z) * Real.sinh (α' z)) *
            (lam z / om z) - partialX ξ z -
          2 * t z * ((t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
            lam z / om z * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z))) /
          (1 - t z ^ 2)) * (Real.cosh (α' z) / Real.sinh (α' z)) =
        Real.exp (ξ' z) * Real.sinh (α' z) * (lam z / om z) *
          (Real.cosh (α' z) / Real.sinh (α' z)) +
        (-partialX α z - 2 * ((t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
            lam z / om z * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z))) /
          (1 - t z ^ 2) +
          (Real.exp (ξ z) * Real.sinh (α z) * (lam z / om z) - partialX ξ z -
            2 * t z * ((t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
              lam z / om z * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z))) /
            (1 - t z ^ 2)) * (Real.cosh (α' z) / Real.sinh (α' z))) := by
      ring
    rw [hsep, hex_term, hcoth']
    have hrem : -partialX α z - 2 * ((t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
          lam z / om z * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z))) /
        (1 - t z ^ 2) +
        (Real.exp (ξ z) * Real.sinh (α z) * (lam z / om z) - partialX ξ z -
          2 * t z * ((t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
            lam z / om z * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z))) /
          (1 - t z ^ 2)) *
        (((1 + t z ^ 2) * Real.cosh (α z) + 2 * t z * Real.sinh (α z)) /
          (-(1 + t z ^ 2) * Real.sinh (α z) - 2 * t z * Real.cosh (α z))) =
        -(partialX α z + partialX ξ z * (Real.cosh (α z) / Real.sinh (α z))) +
          lam z / om z * (Real.exp (ξ z) * Real.cosh (α z)) := by
      obtain ⟨dv, hdv⟩ :
          ∃ x, -(1 + t z ^ 2) * Real.sinh (α z) - 2 * t z * Real.cosh (α z) = x := ⟨_, rfl⟩
      have hdv_ne : dv ≠ 0 := hdv ▸ hnum_ne
      rw [hdv]; field_simp [hshz, homz, h1t2z, hdv_ne]; rw [← hdv]; ring
    rw [hrem]; ring
  have hp'_id : ∀ z ∈ U,
      partialY α' z + partialY ξ' z * (Real.sinh (α' z) / Real.cosh (α' z)) =
        -p_fn z + (mu z / om z) * (H₀_fn z - H₀'_fn z) := by
    intro z hz
    have hchz : Real.cosh (α z) ≠ 0 := (Real.cosh_pos _).ne'
    have hch'z : Real.cosh (α' z) ≠ 0 := (Real.cosh_pos _).ne'
    have homz := hom_ne z hz
    have h1t2z : 1 - t z ^ 2 ≠ 0 := h1_sub_t2_ne z hz
    obtain ⟨hsh'_rat, hch'_rat⟩ :=
      backlundFirstKind_sinh_cosh_alpha' (ha_pos z hz) (h1_add_t_ne z hz) (h1_sub_t_ne z hz)
    have hden_ne : (1 + t z ^ 2) * Real.cosh (α z) + 2 * t z * Real.sinh (α z) ≠ 0 := by
      intro h0; have hc := hch'_rat; rw [h0, zero_div] at hc; exact hch'z hc
    have htanh' : Real.sinh (α' z) / Real.cosh (α' z) =
        (-(1 + t z ^ 2) * Real.sinh (α z) - 2 * t z * Real.cosh (α z)) /
          ((1 + t z ^ 2) * Real.cosh (α z) + 2 * t z * Real.sinh (α z)) := by
      rw [hsh'_rat, hch'_rat]; dsimp only [t] at h1t2z hden_ne ⊢; field_simp [h1t2z, hden_ne]
    rw [hap_y_eq z hz, hxip_y_eq z hz, hty_eq z hz, hp_fn z]
    dsimp only [H₀_fn, H₀'_fn]
    have hex_term : Real.exp (ξ' z) * Real.cosh (α' z) * (mu z / om z) *
        (Real.sinh (α' z) / Real.cosh (α' z)) =
        Real.exp (ξ' z) * Real.sinh (α' z) * (mu z / om z) := by
      field_simp [hch'z]
    have hsep : -partialY α z - 2 * ((t z + Real.sinh (α z) / Real.cosh (α z)) * partialY ξ z -
          mu z / om z * Real.exp (ξ z) * (Real.sinh (α z) + t z * Real.cosh (α z))) /
        (1 - t z ^ 2) +
        ((Real.exp (ξ z) * Real.cosh (α z) - Real.exp (ξ' z) * Real.cosh (α' z)) *
            (mu z / om z) - partialY ξ z -
          2 * t z * ((t z + Real.sinh (α z) / Real.cosh (α z)) * partialY ξ z -
            mu z / om z * Real.exp (ξ z) * (Real.sinh (α z) + t z * Real.cosh (α z))) /
          (1 - t z ^ 2)) * (Real.sinh (α' z) / Real.cosh (α' z)) =
        -(Real.exp (ξ' z) * Real.cosh (α' z) * (mu z / om z) *
          (Real.sinh (α' z) / Real.cosh (α' z))) +
        (-partialY α z - 2 * ((t z + Real.sinh (α z) / Real.cosh (α z)) * partialY ξ z -
            mu z / om z * Real.exp (ξ z) * (Real.sinh (α z) + t z * Real.cosh (α z))) /
          (1 - t z ^ 2) +
          (Real.exp (ξ z) * Real.cosh (α z) * (mu z / om z) - partialY ξ z -
            2 * t z * ((t z + Real.sinh (α z) / Real.cosh (α z)) * partialY ξ z -
              mu z / om z * Real.exp (ξ z) * (Real.sinh (α z) + t z * Real.cosh (α z))) /
            (1 - t z ^ 2)) * (Real.sinh (α' z) / Real.cosh (α' z))) := by
      ring
    rw [hsep, hex_term, htanh']
    have hrem : -partialY α z - 2 * ((t z + Real.sinh (α z) / Real.cosh (α z)) * partialY ξ z -
          mu z / om z * Real.exp (ξ z) * (Real.sinh (α z) + t z * Real.cosh (α z))) /
        (1 - t z ^ 2) +
        (Real.exp (ξ z) * Real.cosh (α z) * (mu z / om z) - partialY ξ z -
          2 * t z * ((t z + Real.sinh (α z) / Real.cosh (α z)) * partialY ξ z -
            mu z / om z * Real.exp (ξ z) * (Real.sinh (α z) + t z * Real.cosh (α z))) /
          (1 - t z ^ 2)) *
        ((-(1 + t z ^ 2) * Real.sinh (α z) - 2 * t z * Real.cosh (α z)) /
          ((1 + t z ^ 2) * Real.cosh (α z) + 2 * t z * Real.sinh (α z))) =
        -(partialY α z + partialY ξ z * (Real.sinh (α z) / Real.cosh (α z))) +
          mu z / om z * (Real.exp (ξ z) * Real.sinh (α z)) := by
      obtain ⟨dv, hdv⟩ :
          ∃ x, (1 + t z ^ 2) * Real.cosh (α z) + 2 * t z * Real.sinh (α z) = x := ⟨_, rfl⟩
      have hdv_ne : dv ≠ 0 := hdv ▸ hden_ne
      rw [hdv]; field_simp [hchz, homz, h1t2z, hdv_ne]; rw [← hdv]; ring
    rw [hrem]; ring
  intro pt hpt
  have hU_pt := hU.mem_nhds hpt
  have hsh_pt := hsinh_α pt hpt
  have hch_pt : Real.cosh (α pt) ≠ 0 := (Real.cosh_pos _).ne'
  have hom_pt := hom_ne pt hpt
  have hnuz := hnu_ne pt hpt
  have hα_d := (hα.contDiffAt hU_pt).differentiableAt (by simp)
  have hξ_d := (hξ.contDiffAt hU_pt).differentiableAt (by simp)
  have hlam_d := (hlam.contDiffAt hU_pt).differentiableAt (by simp)
  have hmu_d := (hmu.contDiffAt hU_pt).differentiableAt (by simp)
  have hom_d := (hom.contDiffAt hU_pt).differentiableAt (by simp)
  have hξ'd := hξ'_diff pt hpt
  have hα'd := hα'_diff pt hpt
  have hαx_d : DifferentiableAt ℝ (partialX α) pt := by
    rw [show partialX α = fun z ↦ fderiv ℝ α z (EuclideanSpace.single 0 1) from
      funext (partialX_def α)]
    exact (((hα.contDiffAt hU_pt).fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hαy_d : DifferentiableAt ℝ (partialY α) pt := by
    rw [show partialY α = fun z ↦ fderiv ℝ α z (EuclideanSpace.single 1 1) from
      funext (partialY_def α)]
    exact (((hα.contDiffAt hU_pt).fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hξx_d : DifferentiableAt ℝ (partialX ξ) pt := by
    rw [show partialX ξ = fun z ↦ fderiv ℝ ξ z (EuclideanSpace.single 0 1) from
      funext (partialX_def ξ)]
    exact (((hξ.contDiffAt hU_pt).fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hξy_d : DifferentiableAt ℝ (partialY ξ) pt := by
    rw [show partialY ξ = fun z ↦ fderiv ℝ ξ z (EuclideanSpace.single 1 1) from
      funext (partialY_def ξ)]
    exact (((hξ.contDiffAt hU_pt).fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hd_ch := hα_d.cosh; have hd_sh := hα_d.sinh
  have hd_coth := differentiableAt_fun_div hd_ch hd_sh hsh_pt
  have hd_tanh := differentiableAt_fun_div hd_sh hd_ch hch_pt
  have hd_q : DifferentiableAt ℝ q_fn pt := by
    rw [funext hq_fn]; exact hαx_d.fun_add (hξx_d.fun_mul hd_coth)
  have hd_p : DifferentiableAt ℝ p_fn pt := by
    rw [funext hp_fn]; exact hαy_d.fun_add (hξy_d.fun_mul hd_tanh)
  have hd_lomo := differentiableAt_fun_div hlam_d hom_d hom_pt
  have hd_muom := differentiableAt_fun_div hmu_d hom_d hom_pt
  have hd_K₀ : DifferentiableAt ℝ K₀_fn pt := hξ_d.exp.fun_mul hd_ch
  have hd_H₀ : DifferentiableAt ℝ H₀_fn pt := hξ_d.exp.fun_mul hd_sh
  have hd_K₀'n : DifferentiableAt ℝ K₀'n_fn pt := hξ'd.exp.fun_mul hα'd.cosh
  have hd_H₀' : DifferentiableAt ℝ H₀'_fn pt := hξ'd.exp.fun_mul hα'd.sinh
  have hev1 :
      (fun z ↦ partialX α' z + partialX ξ' z * (Real.cosh (α' z) / Real.sinh (α' z))) =ᶠ[nhds pt]
      fun z ↦ -q_fn z + (lam z / om z) * (K₀_fn z + K₀'n_fn z) := by
    filter_upwards [hU_pt] with z hz using hq'_id z hz
  have hev2 :
      (fun z ↦ partialY α' z + partialY ξ' z * (Real.sinh (α' z) / Real.cosh (α' z))) =ᶠ[nhds pt]
      fun z ↦ -p_fn z + (mu z / om z) * (H₀_fn z - H₀'_fn z) := by
    filter_upwards [hU_pt] with z hz using hp'_id z hz
  rw [partialX_def, hev1.fderiv_eq, ← partialX_def, partialY_def, hev2.fderiv_eq, ← partialY_def,
    partialX_add hd_q.fun_neg (hd_lomo.fun_mul (hd_K₀.fun_add hd_K₀'n)),
    partialX_neg, partialX_mul hd_lomo (hd_K₀.fun_add hd_K₀'n),
    partialX_add hd_K₀ hd_K₀'n, partialX_div hlam_d hom_d hom_pt,
    partialY_add hd_p.fun_neg (hd_muom.fun_mul (hd_H₀.fun_sub hd_H₀')),
    partialY_neg, partialY_mul hd_muom (hd_H₀.fun_sub hd_H₀'),
    partialY_sub hd_H₀ hd_H₀', partialY_div hmu_d hom_d hom_pt]
  have hK₀_x : partialX K₀_fn pt = H₀_fn pt * q_fn pt := by
    dsimp only [K₀_fn, H₀_fn]; rw [hq_fn pt]
    rw [partialX_mul hξ_d.exp hd_ch, partialX_exp hξ_d, partialX_cosh hα_d]
    field_simp [hsh_pt]; ring
  have hH₀_y : partialY H₀_fn pt = K₀_fn pt * p_fn pt := by
    dsimp only [H₀_fn, K₀_fn]; rw [hp_fn pt]
    rw [partialY_mul hξ_d.exp hd_sh, partialY_exp hξ_d, partialY_sinh hα_d]
    field_simp [hch_pt]; ring
  have hK₀'n_x : partialX K₀'n_fn pt =
      H₀'_fn pt * (-q_fn pt + (lam pt / om pt) * (K₀_fn pt + K₀'n_fn pt)) := by
    rw [← hq'_id pt hpt]
    have hsh'p := hsinh_α' pt hpt
    dsimp only [K₀'n_fn, H₀'_fn, ξ', α']
    rw [partialX_mul hξ'd.exp hα'd.cosh, partialX_exp hξ'd, partialX_cosh hα'd]
    field_simp [hsh'p]; ring
  have hH₀'_y : partialY H₀'_fn pt =
      K₀'n_fn pt * (-p_fn pt + (mu pt / om pt) * (H₀_fn pt - H₀'_fn pt)) := by
    rw [← hp'_id pt hpt]
    have hch'p :
        Real.cosh (backlundFirstKindAlpha (h pt) (α pt) (ξ pt) (om pt) (phi pt)) ≠ 0 :=
      (Real.cosh_pos _).ne'
    dsimp only [H₀'_fn, K₀'n_fn, ξ', α']
    rw [partialY_mul hξ'd.exp hα'd.sinh, partialY_exp hξ'd, partialY_sinh hα'd]
    field_simp [hch'p]; ring
  obtain ⟨_, _, _, h4_orig⟩ := hgov pt hpt
  have hqxp_y : partialX q_fn pt + partialY p_fn pt = -H₀_fn pt * K₀_fn pt := by
    rw [funext hq_fn, funext hp_fn]
    dsimp only [H₀_fn, K₀_fn]
    have hexp_2ξ : Real.exp (2 * ξ pt) = Real.exp (ξ pt) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [hexp_2ξ] at h4_orig
    linear_combination h4_orig
  obtain ⟨_, _, _, hH_val, hK_val, _, _, _, _⟩ :=
    thm_main2_1st_algebra hm hom_pt hnuz (ht_pos pt hpt) (ha_pos pt hpt)
  rw [backlundAuxH_def] at hH_val
  rw [backlundAuxK_def] at hK_val
  have hchi_sub : chi pt = nu pt + q_n * phi pt ^ 2 / (2 * om pt) := by
    dsimp only [nu]; rw [backlundNu_def]; ring
  obtain ⟨⟨hlx, _, hox, _, _⟩, ⟨_, hmy, hoy, _, _⟩⟩ := hlax pt hpt
  have hlamx_simp : partialX lam pt =
      -p_fn pt * mu pt - H₀_fn pt * om pt + m * nu pt * (H₀_fn pt - H₀'_fn pt) := by
    rw [hlx, hchi_sub]
    dsimp only [H₀_fn, H₀'_fn, ξ', α']
    linear_combination hH_val
  have hmuy_simp : partialY mu pt =
      -q_fn pt * lam pt - K₀_fn pt * om pt + m * nu pt * (K₀_fn pt + K₀'n_fn pt) := by
    rw [hmy, hchi_sub]
    dsimp only [K₀_fn, K₀'n_fn, ξ', α']
    linear_combination hK_val
  have hinv_poly : lam pt ^ 2 + mu pt ^ 2 + om pt ^ 2 - 2 * m * om pt * nu pt = 0 := by
    have hinv_pt := hinv pt hpt; rw [scalarLaxPairInvariant_def] at hinv_pt
    rw [hchi_sub] at hinv_pt; field_simp [hom_pt] at hinv_pt; linarith
  have hox_fn : partialX om pt = H₀_fn pt * lam pt := hox
  have hoy_fn : partialY om pt = K₀_fn pt * mu pt := hoy
  have hH₀'_mul_K₀'n :
      Real.exp (2 * ξ' pt) * Real.sinh (α' pt) * Real.cosh (α' pt) = H₀'_fn pt * K₀'n_fn pt := by
    dsimp only [H₀'_fn, K₀'n_fn]
    rw [two_mul, Real.exp_add]
    ring
  rw [hK₀_x, hH₀_y, hK₀'n_x, hH₀'_y, hlamx_simp, hmuy_simp, hox_fn, hoy_fn, hH₀'_mul_K₀'n]
  have hq_sub : -partialX q_fn pt = partialY p_fn pt + H₀_fn pt * K₀_fn pt := by
    linear_combination -hqxp_y
  rw [hq_sub]
  field_simp [hom_pt]
  linear_combination ((H₀'_fn pt - H₀_fn pt) * (K₀_fn pt + K₀'n_fn pt)) * hinv_poly

end Papers.arxiv_2510_19284

end
