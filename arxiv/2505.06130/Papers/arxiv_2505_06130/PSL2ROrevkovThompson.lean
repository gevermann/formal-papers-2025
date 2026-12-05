module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2505_06130.PSL2RElliptic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Orevkov's Triple-Product Criterion and Thompson's Commutator Theorem in `PSL(2, ℝ)`

This module formalizes Orevkov's triple-product criterion and Thompson's commutator theorem for
`PSL(2, ℝ)` from Section 3 of Daan Heus, *Powers of commutators in infinite groups*
(`main.tex`, `arXiv:2505.06130v1`):

1. **Orevkov's criterion for triple products of elliptic conjugacy classes**:
   For nonzero `a, b, c : AddCircle (1 : ℝ)` with `(0, 1)` representatives `α, β, γ`,
   `1 ∈ C_a C_b C_c` if and only if `¬ (1 < α + β + γ ∧ α + β + γ < 2)`.
2. **Thompson's commutator theorem for `PSL(2, ℝ)`**:
   Every element `g : PSL(2, ℝ)` is a commutator `⁅u, v⁆ = g`.

## Main declarations

* `Papers.«arxiv-2505.06130».one_mem_prod_pslRotClass_coe_iff`,
  `Papers.«arxiv-2505.06130».one_mem_prod_pslRotClass_iff`
* `Papers.«arxiv-2505.06130».exists_commutatorElement_eq`

## Source correspondence

* `main.tex` lines 367–370 (`\label{Lemma: Orevkov}`):
  `Papers.«arxiv-2505.06130».one_mem_prod_pslRotClass_iff`.
* `main.tex` line 505 (Thompson Theorem 3 for `PSL(2, ℝ)`):
  `Papers.«arxiv-2505.06130».exists_commutatorElement_eq`.
-/

public section

open scoped commutatorElement MatrixGroups

namespace Papers.arxiv_2505_06130

open UpperHalfPlane Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup

/-! ### Orevkov's triple-product criterion in `PSL(2, ℝ)` -/

private lemma conjRotation_mul_conjRotation_sub_entry (α β t : ℝ) :
    ((conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 0 -
      ((conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      2 * (Real.cos (β * Real.pi) * Real.sin (α * Real.pi) +
        Real.cosh t * Real.sin (β * Real.pi) * Real.cos (α * Real.pi)) := by
  have hca : Real.cos (-α * Real.pi) = Real.cos (α * Real.pi) := by rw [neg_mul, Real.cos_neg]
  have hsa : Real.sin (-α * Real.pi) = -Real.sin (α * Real.pi) := by rw [neg_mul, Real.sin_neg]
  have hcb : Real.cos (-β * Real.pi) = Real.cos (β * Real.pi) := by rw [neg_mul, Real.cos_neg]
  have hsb : Real.sin (-β * Real.pi) = -Real.sin (β * Real.pi) := by rw [neg_mul, Real.sin_neg]
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_conjRotation, coe_conjRotation, Real.cosh_eq,
    hca, hsa, hcb, hsb]
  simp only [Real.exp_zero, neg_zero, one_mul, mul_neg, neg_neg, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma trace_conjRotation_zero_mul (α β t : ℝ) :
    ((conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cos (α * Real.pi) * Real.cos (β * Real.pi) -
        2 * Real.cosh t * (Real.sin (α * Real.pi) * Real.sin (β * Real.pi)) := by
  have hca : Real.cos (-α * Real.pi) = Real.cos (α * Real.pi) := by rw [neg_mul, Real.cos_neg]
  have hsa : Real.sin (-α * Real.pi) = -Real.sin (α * Real.pi) := by rw [neg_mul, Real.sin_neg]
  have hcb : Real.cos (-β * Real.pi) = Real.cos (β * Real.pi) := by rw [neg_mul, Real.cos_neg]
  have hsb : Real.sin (-β * Real.pi) = -Real.sin (β * Real.pi) := by rw [neg_mul, Real.sin_neg]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, trace_conjRotation_mul_conjRotation, hca, hsa, hcb, hsb]
  ring

private lemma exists_conjRotation_of_mem_prod {α β γ : ℝ}
    {x y z : PSL(2, ℝ)}
    (hx : x ∈ (pslRotClass (α : AddCircle (1 : ℝ))).carrier)
    (hy : y ∈ (pslRotClass (β : AddCircle (1 : ℝ))).carrier)
    (hz : z ∈ (pslRotClass (γ : AddCircle (1 : ℝ))).carrier)
    (hxyz : x * y * z = 1) :
    ∃ t : ℝ, IsConj ((conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t :
        SL(2, ℝ)) : PSL(2, ℝ)) (pslRot (γ : AddCircle (1 : ℝ)))⁻¹ := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_def,
    ConjClasses.mk_eq_mk_iff_isConj] at hx hy hz
  obtain ⟨g₁, hg₁⟩ := isConj_iff.mp hx
  let x₁ : PSL(2, ℝ) := g₁ * x * g₁⁻¹
  let y₁ : PSL(2, ℝ) := g₁ * y * g₁⁻¹
  let z₁ : PSL(2, ℝ) := g₁ * z * g₁⁻¹
  have hx₁ : x₁ = pslRot (α : AddCircle (1 : ℝ)) := hg₁
  have hy₁_conj : IsConj (pslRot (β : AddCircle (1 : ℝ))) y₁ :=
    hy.symm.trans (isConj_iff.mpr ⟨g₁, rfl⟩)
  obtain ⟨h, hh⟩ := isConj_iff.mp hy₁_conj
  obtain ⟨θ, _, _⟩ := TauCeti.UpperHalfPlane.exists_rotation_smul_re_eq_zero (h • UpperHalfPlane.I)
  let r : PSL(2, ℝ) := (rotation θ : PSL(2, ℝ))
  have hr_comm : Commute r (pslRot (α : AddCircle (1 : ℝ))) := by
    rw [Commute, SemiconjBy, pslRot_coe, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← rotation_add, ← rotation_add, add_comm]
  let w : UpperHalfPlane := (r * h) • UpperHalfPlane.I
  have hw_re : w.re = 0 := by
    dsimp only [w, r]
    rwa [mul_smul, UpperHalfPlane.pslMk_smul]
  let t : ℝ := Real.log w.im
  have hw_eq_diag : (diagExp t : PSL(2, ℝ)) • UpperHalfPlane.I = w := by
    rw [UpperHalfPlane.pslMk_smul, diagExp_smul_I]
    ext1; apply Complex.ext <;> simp [t, hw_re, Real.exp_log w.im_pos]
  let k : PSL(2, ℝ) := (diagExp t : PSL(2, ℝ))⁻¹ * (r * h)
  have hkI : k • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp only [k]
    rw [mul_smul, show (r * h) • UpperHalfPlane.I = w from rfl, ← hw_eq_diag, ← mul_smul,
      inv_mul_cancel, one_smul]
  obtain ⟨φ, hφ⟩ := exists_rotation_eq_of_smul_I_eq_I hkI
  have hk_comm : Commute k (pslRot (β : AddCircle (1 : ℝ))) := by
    rw [Commute, SemiconjBy, hφ, pslRot_coe, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← rotation_add, ← rotation_add, add_comm]
  have hy₂ : r * y₁ * r⁻¹ = (conjRotation (-β * Real.pi) t : PSL(2, ℝ)) := by
    have h1 : r * y₁ * r⁻¹ = (r * h) * pslRot (β : AddCircle (1 : ℝ)) * (r * h)⁻¹ := by
      rw [← hh]; group
    have h2 : r * h = (diagExp t : PSL(2, ℝ)) * k := by dsimp only [k]; group
    have hk_conj : k * pslRot (β : AddCircle (1 : ℝ)) * k⁻¹ = pslRot (β : AddCircle (1 : ℝ)) := by
      rw [hk_comm.eq, mul_assoc, mul_inv_cancel, mul_one]
    rw [h1, h2, show ((diagExp t : PSL(2, ℝ)) * k) * pslRot (β : AddCircle (1 : ℝ)) *
        ((diagExp t : PSL(2, ℝ)) * k)⁻¹ =
      (diagExp t : PSL(2, ℝ)) * (k * pslRot (β : AddCircle (1 : ℝ)) * k⁻¹) *
        (diagExp t : PSL(2, ℝ))⁻¹ by group, hk_conj, pslRot_coe, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, diagExp_conj_rotation]
  have hx₂ : r * x₁ * r⁻¹ = (conjRotation (-α * Real.pi) 0 : PSL(2, ℝ)) := by
    rw [hx₁, hr_comm.eq, mul_assoc, mul_inv_cancel, mul_one, pslRot_coe, conjRotation_zero_right]
  have hprod : (r * x₁ * r⁻¹) * (r * y₁ * r⁻¹) = (r * z₁ * r⁻¹)⁻¹ := by
    have hxyz₁ : x₁ * y₁ * z₁ = 1 := by
      dsimp only [x₁, y₁, z₁]
      calc g₁ * x * g₁⁻¹ * (g₁ * y * g₁⁻¹) * (g₁ * z * g₁⁻¹) = g₁ * (x * y * z) * g₁⁻¹ := by
            group
        _ = 1 := by rw [hxyz]; group
    exact eq_inv_of_mul_eq_one_left <| by
      calc (r * x₁ * r⁻¹) * (r * y₁ * r⁻¹) * (r * z₁ * r⁻¹) = r * (x₁ * y₁ * z₁) * r⁻¹ := by group
        _ = 1 := by rw [hxyz₁]; group
  refine ⟨t, ?_⟩
  rw [QuotientGroup.mk_mul, ← hx₂, ← hy₂, hprod]
  have hz₁_conj : IsConj z₁ (pslRot (γ : AddCircle (1 : ℝ))) :=
    (isConj_iff.mpr ⟨g₁⁻¹, by dsimp only [z₁]; group⟩).trans hz
  have hz₂_conj : IsConj (r * z₁ * r⁻¹) (pslRot (γ : AddCircle (1 : ℝ))) :=
    (isConj_iff.mpr ⟨r⁻¹, by group⟩).trans hz₁_conj
  exact TauCeti.isConj_inv_iff.mpr hz₂_conj

private lemma conjRotation_mul_ineq_of_isConj {α β t δ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1)
    (hconj : IsConj (conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t)
      (rotation (-δ * Real.pi))) :
    Real.cos (δ * Real.pi) ≤ Real.cos ((α + β) * Real.pi) ∧
      (δ < 0 → Real.cos (β * Real.pi) < Real.cos (α * Real.pi) * Real.cos (δ * Real.pi)) ∧
      (0 < δ → Real.cos (α * Real.pi) * Real.cos (δ * Real.pi) < Real.cos (β * Real.pi)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have htr : ((conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace =
      (rotation (-δ * Real.pi) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [← hg, trace_conj_sl2]
  rw [trace_conjRotation_zero_mul, trace_rotation_neg_mul_pi] at htr
  have hcos_eq : Real.cosh t * (Real.sin (α * Real.pi) * Real.sin (β * Real.pi)) =
      Real.cos (α * Real.pi) * Real.cos (β * Real.pi) - Real.cos (δ * Real.pi) := by linarith
  have hsinα := sin_mul_pi_pos_of_mem_Ioo hα
  have hsin_prod := mul_pos hsinα (sin_mul_pi_pos_of_mem_Ioo hβ)
  have hcosh1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hcos_le : Real.cos (δ * Real.pi) ≤ Real.cos ((α + β) * Real.pi) := by
    rw [add_mul, Real.cos_add]; nlinarith
  have hsgn := entry_sub_entry_conj_rotation g⁻¹ δ
  have hrot_inv : g⁻¹ * rotation (-δ * Real.pi) * (g⁻¹)⁻¹ =
      conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t := by rw [inv_inv, ← hg]; group
  rw [hrot_inv, conjRotation_mul_conjRotation_sub_entry] at hsgn
  have hsum_pos : 0 < (g⁻¹) 0 0 ^ 2 + (g⁻¹) 0 1 ^ 2 + (g⁻¹) 1 0 ^ 2 + (g⁻¹) 1 1 ^ 2 := by
    linarith [sum_sq_ge_two_of_sl2 g⁻¹]
  have hidentity : Real.sin (α * Real.pi) * (Real.cos (β * Real.pi) * Real.sin (α * Real.pi) +
      Real.cosh t * Real.sin (β * Real.pi) * Real.cos (α * Real.pi)) =
      Real.cos (β * Real.pi) - Real.cos (α * Real.pi) * Real.cos (δ * Real.pi) := by
    have hsc := Real.sin_sq_add_cos_sq (α * Real.pi)
    calc Real.sin (α * Real.pi) * (Real.cos (β * Real.pi) * Real.sin (α * Real.pi) +
          Real.cosh t * Real.sin (β * Real.pi) * Real.cos (α * Real.pi))
        = Real.sin (α * Real.pi) ^ 2 * Real.cos (β * Real.pi) + Real.cos (α * Real.pi) *
            (Real.cosh t * (Real.sin (α * Real.pi) * Real.sin (β * Real.pi))) := by ring
      _ = (Real.sin (α * Real.pi) ^ 2 + Real.cos (α * Real.pi) ^ 2) * Real.cos (β * Real.pi) -
            Real.cos (α * Real.pi) * Real.cos (δ * Real.pi) := by rw [hcos_eq]; ring
      _ = Real.cos (β * Real.pi) - Real.cos (α * Real.pi) * Real.cos (δ * Real.pi) := by
          rw [hsc, one_mul]
  refine ⟨hcos_le, fun hδneg ↦ ?_, fun hδpos ↦ ?_⟩
  · have hsin_neg : Real.sin (δ * Real.pi) < 0 := by
      rw [← neg_neg (δ * Real.pi), Real.sin_neg, neg_lt_zero, ← neg_mul]
      exact sin_mul_pi_pos_of_mem_Ioo ⟨neg_pos.mpr hδneg, by linarith [hδ.1]⟩
    have hprod_neg : Real.cos (β * Real.pi) * Real.sin (α * Real.pi) +
        Real.cosh t * Real.sin (β * Real.pi) * Real.cos (α * Real.pi) < 0 := by nlinarith
    have hsub_neg := mul_neg_of_pos_of_neg hsinα hprod_neg
    rw [hidentity] at hsub_neg; linarith
  · have hsin_pos : 0 < Real.sin (δ * Real.pi) := sin_mul_pi_pos_of_mem_Ioo ⟨hδpos, hδ.2⟩
    have hprod_pos : 0 < Real.cos (β * Real.pi) * Real.sin (α * Real.pi) +
        Real.cosh t * Real.sin (β * Real.pi) * Real.cos (α * Real.pi) := by nlinarith
    have hsub_pos := mul_pos hsinα hprod_pos
    rw [hidentity] at hsub_pos; linarith

private lemma cos_two_sub_mul_pi (x : ℝ) :
    Real.cos ((2 - x) * Real.pi) = Real.cos (x * Real.pi) := by
  have h : (2 - x) * Real.pi = 2 * Real.pi - x * Real.pi := by ring
  rw [h, Real.cos_two_pi_sub]

private lemma orevkov_forward_lift_pos {α β γ t : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hhi : α + β + γ < 2)
    (hconj : IsConj (conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t)
      (rotation (-(-γ) * Real.pi))) : False := by
  have hγ_mem : -γ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have ⟨hcos_le, hneg, _⟩ := conjRotation_mul_ineq_of_isConj hα hβ hγ_mem hconj
  have hlt_cos := hneg (by linarith [hγ.1])
  rw [neg_mul, Real.cos_neg] at hcos_le hlt_cos
  rcases le_or_gt (α + β) 1 with hab | hab
  · have hle : α + β ≤ γ := cos_mul_pi_le_imp_le
      ⟨by linarith [hα.1, hβ.1], hab⟩ ⟨hγ.1.le, hγ.2.le⟩ hcos_le
    have hcos_ba : Real.cos ((γ - α) * Real.pi) ≤ Real.cos (β * Real.pi) :=
      le_imp_cos_mul_pi_le ⟨hβ.1.le, hβ.2.le⟩
        ⟨by linarith [hβ.1], by linarith [hγ.2, hα.1]⟩ (by linarith)
    rw [sub_mul, Real.cos_sub] at hcos_ba
    have hsin_pos := mul_pos (sin_mul_pi_pos_of_mem_Ioo hγ) (sin_mul_pi_pos_of_mem_Ioo hα)
    linarith
  · rw [← cos_two_sub_mul_pi (α + β)] at hcos_le
    have hle : 2 - (α + β) ≤ γ := cos_mul_pi_le_imp_le
      ⟨by linarith [hα.2, hβ.2], by linarith⟩ ⟨hγ.1.le, hγ.2.le⟩ hcos_le
    linarith

private lemma orevkov_forward_lift_neg {α β γ t : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hlo : 1 < α + β + γ)
    (hconj : IsConj (conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t)
      (rotation (-(1 - γ) * Real.pi))) : False := by
  have h1γ_mem : 1 - γ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have ⟨hcos_le, _, hpos⟩ := conjRotation_mul_ineq_of_isConj hα hβ h1γ_mem hconj
  have hgt_cos := hpos (by linarith [hγ.2])
  have hcos_1γ : Real.cos ((1 - γ) * Real.pi) = -Real.cos (γ * Real.pi) := by
    rw [sub_mul, one_mul, Real.cos_pi_sub]
  rw [hcos_1γ] at hgt_cos
  rcases le_or_gt (α + β) 1 with hab | hab
  · have hle : α + β ≤ 1 - γ := cos_mul_pi_le_imp_le
      ⟨by linarith [hα.1, hβ.1], hab⟩ ⟨by linarith [hγ.2], by linarith [hγ.1]⟩ hcos_le
    linarith
  · rw [← cos_two_sub_mul_pi (α + β)] at hcos_le
    have hle : 2 - (α + β) ≤ 1 - γ := cos_mul_pi_le_imp_le
      ⟨by linarith [hα.2, hβ.2], by linarith⟩ ⟨by linarith [hγ.2], by linarith [hγ.1]⟩ hcos_le
    have hcos_ab : Real.cos ((α - γ) * Real.pi) ≤ Real.cos ((1 - β) * Real.pi) :=
      le_imp_cos_mul_pi_le ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
        ⟨by linarith [hβ.2], by linarith [hα.2, hγ.1]⟩ (by linarith [hβ.2])
    have hcos_1b : Real.cos ((1 - β) * Real.pi) = -Real.cos (β * Real.pi) := by
      rw [sub_mul, one_mul, Real.cos_pi_sub]
    rw [hcos_1b, sub_mul, Real.cos_sub] at hcos_ab
    have hsin_pos := mul_pos (sin_mul_pi_pos_of_mem_Ioo hα) (sin_mul_pi_pos_of_mem_Ioo hγ)
    linarith

private lemma exists_t_conjRotation_mul_trace_eq {α β γ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : α + β + γ < 1) :
    let P : ℝ → SL(2, ℝ) := fun t ↦ conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t
    ∃ tStar : ℝ, 0 ≤ tStar ∧
      (P tStar : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cos ((1 - γ) * Real.pi) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ tStar →
        |(P t : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2) ∧
      0 < (P tStar : Matrix (Fin 2) (Fin 2) ℝ) 1 0 -
        (P tStar : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
  intro P
  let f : ℝ → ℝ := fun t ↦ (P t : Matrix (Fin 2) (Fin 2) ℝ).trace
  let target : ℝ := 2 * Real.cos ((1 - γ) * Real.pi)
  have hsin_prod : 0 < Real.sin (α * Real.pi) * Real.sin (β * Real.pi) :=
    mul_pos (sin_mul_pi_pos_of_mem_Ioo hα) (sin_mul_pi_pos_of_mem_Ioo hβ)
  have hf_eq (t : ℝ) : f t = 2 * Real.cos (α * Real.pi) * Real.cos (β * Real.pi) -
      2 * Real.cosh t * (Real.sin (α * Real.pi) * Real.sin (β * Real.pi)) :=
    trace_conjRotation_zero_mul α β t
  have hf0 : f 0 = 2 * Real.cos ((α + β) * Real.pi) := by
    rw [hf_eq, Real.cosh_zero, add_mul, Real.cos_add]; ring
  have hlt_target : target < f 0 := by
    rw [hf0]
    have h1 : (α + β) * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg (by linarith [hα.1, hβ.1]) Real.pi_pos.le,
        mul_le_of_le_one_left Real.pi_pos.le (by linarith [hγ.1])⟩
    have h2 : (1 - γ) * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg (by linarith [hγ.2]) Real.pi_pos.le,
        mul_le_of_le_one_left Real.pi_pos.le (by linarith [hγ.1])⟩
    have hcos_lt : Real.cos ((1 - γ) * Real.pi) < Real.cos ((α + β) * Real.pi) :=
      Real.strictAntiOn_cos h1 h2 (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos)
    linarith
  let M : ℝ := (Real.cos (α * Real.pi) * Real.cos (β * Real.pi) - Real.cos ((1 - γ) * Real.pi)) /
    (Real.sin (α * Real.pi) * Real.sin (β * Real.pi))
  let T : ℝ := max 0 (2 * M)
  have hT_nonneg : 0 ≤ T := le_max_left _ _
  have hcoshT : M < Real.cosh T := by
    have := Real.exp_pos (-T); have := Real.add_one_le_exp T; have : 2 * M ≤ T := le_max_right _ _
    rw [Real.cosh_eq]; linarith
  have hfT : f T ≤ target := by
    rw [hf_eq]
    have hmul : M * (Real.sin (α * Real.pi) * Real.sin (β * Real.pi)) =
        Real.cos (α * Real.pi) * Real.cos (β * Real.pi) - Real.cos ((1 - γ) * Real.pi) :=
      div_mul_cancel₀ _ hsin_prod.ne'
    have hlt_mul := mul_lt_mul_of_pos_right hcoshT hsin_prod
    dsimp only [target]; linarith
  have hf_cont : Continuous f := by
    have hfun : f = fun t ↦ 2 * Real.cos (α * Real.pi) * Real.cos (β * Real.pi) -
        2 * Real.cosh t * (Real.sin (α * Real.pi) * Real.sin (β * Real.pi)) := funext hf_eq
    rw [hfun]; fun_prop
  obtain ⟨tStar, htStar_mem, htStar⟩ :=
    intermediate_value_Icc' hT_nonneg hf_cont.continuousOn ⟨hfT, hlt_target.le⟩
  have hf_lt_two (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ tStar) : |f t| < 2 := by
    have hcosh_le := Real.cosh_strictMonoOn.monotoneOn ht0 htStar_mem.1 ht1
    have hcosh_ge : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hft_le : f t ≤ f 0 := by rw [hf_eq, hf_eq, Real.cosh_zero]; nlinarith
    have hft_ge : f tStar ≤ f t := by rw [hf_eq, hf_eq]; nlinarith
    have hf0_lt : f 0 < 2 := by
      rw [hf0]
      have hcos_lt1 : Real.cos ((α + β) * Real.pi) < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨mul_nonneg (by linarith [hα.1, hβ.1]) Real.pi_pos.le,
            mul_le_of_le_one_left Real.pi_pos.le (by linarith [hγ.1])⟩
          (mul_pos (by linarith [hα.1, hβ.1]) Real.pi_pos)
      linarith
    have htarget_gt : -2 < target := by
      dsimp only [target]
      have hcos_gt : -1 < Real.cos ((1 - γ) * Real.pi) := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos
          ⟨mul_nonneg (by linarith [hγ.2]) Real.pi_pos.le,
            mul_le_of_le_one_left Real.pi_pos.le (by linarith [hγ.1])⟩
          (⟨Real.pi_pos.le, le_rfl⟩ : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi)
          (by nlinarith [hγ.1, Real.pi_pos] : (1 - γ) * Real.pi < Real.pi)
      linarith
    rw [abs_lt]; exact ⟨by linarith [htStar], by linarith⟩
  let g : ℝ → ℝ := fun t ↦ (P t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 -
    (P t : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  have hg_eq (t : ℝ) : g t = 2 * (Real.cos (β * Real.pi) * Real.sin (α * Real.pi) +
      Real.cosh t * Real.sin (β * Real.pi) * Real.cos (α * Real.pi)) :=
    conjRotation_mul_conjRotation_sub_entry α β t
  have hg0 : 0 < g 0 := by
    rw [hg_eq, Real.cosh_zero]
    have hsin_sum := sin_mul_pi_pos_of_mem_Ioo (c := α + β)
      ⟨by linarith [hα.1, hβ.1], by linarith [hγ.1]⟩
    rw [add_mul, Real.sin_add] at hsin_sum; linarith
  have hg_ne (t : ℝ) (ht : t ∈ Set.Icc 0 tStar) : g t ≠ 0 := by
    intro hg0_t
    have hEll := (Matrix.isElliptic_iff_abs_trace_lt_two (P t).det_coe).mpr (hf_lt_two t ht.1 ht.2)
    set M := (P t : Matrix (Fin 2) (Fin 2) ℝ)
    have hprod_neg : M 0 1 * M 1 0 < 0 := by
      have hdiscr := hEll
      rw [Matrix.IsElliptic, Matrix.discr_fin_two, Matrix.trace_fin_two,
        Matrix.det_fin_two] at hdiscr
      nlinarith [sq_nonneg (M 0 0 - M 1 1)]
    have heq : M 1 0 = M 0 1 := sub_eq_zero.mp hg0_t
    rw [heq] at hprod_neg
    exact (sq_nonneg (M 0 1)).not_gt (by simpa [sq] using hprod_neg)
  have hg_cont : Continuous g := by
    have hfun : g = fun t ↦ 2 * (Real.cos (β * Real.pi) * Real.sin (α * Real.pi) +
        Real.cosh t * Real.sin (β * Real.pi) * Real.cos (α * Real.pi)) := funext hg_eq
    rw [hfun]; fun_prop
  have hg_pos : 0 < g tStar := by
    by_contra hle
    obtain ⟨s, hs_mem, hs0⟩ :=
      intermediate_value_Icc' htStar_mem.1 hg_cont.continuousOn ⟨not_lt.mp hle, hg0.le⟩
    exact hg_ne s hs_mem hs0
  exact ⟨tStar, htStar_mem.1, htStar, hf_lt_two, hg_pos⟩

private lemma exists_one_mem_prod_of_sum_lt_one {α β γ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : α + β + γ < 1) :
    (1 : PSL(2, ℝ)) ∈ {w | ∃ x ∈ (pslRotClass (α : AddCircle (1 : ℝ))).carrier,
      ∃ y ∈ (pslRotClass (β : AddCircle (1 : ℝ))).carrier,
      ∃ z ∈ (pslRotClass (γ : AddCircle (1 : ℝ))).carrier, x * y * z = w} := by
  let P : ℝ → SL(2, ℝ) := fun t ↦ conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) t
  obtain ⟨tStar, htStar0, htStar_tr, hf_lt_two, hg_pos⟩ :=
    exists_t_conjRotation_mul_trace_eq hα hβ hγ hsum
  obtain ⟨c, ⟨hc_mem, hc0, hconj_c⟩, _⟩ :=
    existsUnique_isConj_rotation_of_abs_trace_lt_two (hf_lt_two tStar htStar0 le_rfl)
  have hcos_c : Real.cos (c * Real.pi) = Real.cos ((1 - γ) * Real.pi) := by
    obtain ⟨q, hq⟩ := isConj_iff.mp hconj_c
    have htr_c : (P tStar : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cos (c * Real.pi) := by
      have := congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ).trace) hq
      rw [trace_conj_sl2, trace_rotation_neg_mul_pi] at this
      exact this
    linarith
  have h1γ_Ioo : 1 - γ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have habs := abs_eq_abs_of_cos_mul_pi_eq hc_mem h1γ_Ioo hcos_c
  rw [abs_of_pos (by linarith [hγ.2] : 0 < 1 - γ)] at habs
  have hc_pos : 0 < c := by
    by_contra hcle
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hcle) hc0
    obtain ⟨q, hq⟩ := isConj_iff.mp hconj_c
    have hentry := entry_sub_entry_conj_rotation q⁻¹ c
    have hP_eq : q⁻¹ * rotation (-c * Real.pi) * (q⁻¹)⁻¹ =
        conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) tStar := by
      rw [inv_inv, ← hq]; group
    rw [hP_eq] at hentry
    have hsin_neg : Real.sin (c * Real.pi) < 0 := by
      rw [← neg_neg (c * Real.pi), Real.sin_neg, neg_lt_zero, ← neg_mul]
      exact sin_mul_pi_pos_of_mem_Ioo ⟨neg_pos.mpr hc_neg, by linarith [hc_mem.1]⟩
    have hsum_pos : 0 < (q⁻¹) 0 0 ^ 2 + (q⁻¹) 0 1 ^ 2 + (q⁻¹) 1 0 ^ 2 + (q⁻¹) 1 1 ^ 2 := by
      linarith [sum_sq_ge_two_of_sl2 q⁻¹]
    have hg_neg : ((conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) tStar :
        SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 -
        ((conjRotation (-α * Real.pi) 0 * conjRotation (-β * Real.pi) tStar :
          SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 < 0 := by
      rw [hentry]
      exact mul_neg_of_pos_of_neg hsum_pos hsin_neg
    dsimp only [P] at hg_pos
    linarith
  rw [abs_of_pos hc_pos] at habs
  rw [habs] at hconj_c
  have hrot_neg : rotation (-(1 - γ) * Real.pi) = -(rotation (γ * Real.pi)) := by
    have h := neg_rotation_neg_mul_pi (1 - γ)
    rw [show -((1 - γ) - 1) * Real.pi = γ * Real.pi by ring] at h
    exact (neg_eq_iff_eq_neg.mpr h.symm).symm
  rw [hrot_neg] at hconj_c
  have hconj_psl : IsConj ((P tStar : SL(2, ℝ)) : PSL(2, ℝ))
      (pslRot (γ : AddCircle (1 : ℝ)))⁻¹ := by
    have hmk : ((-(rotation (γ * Real.pi)) : SL(2, ℝ)) : PSL(2, ℝ)) =
        (pslRot (γ : AddCircle (1 : ℝ)))⁻¹ := by
      rw [mk_neg, pslRot_coe, ← QuotientGroup.mk_inv, rotation_inv,
        show -(-γ * Real.pi) = γ * Real.pi by ring]
    rw [← hmk]
    exact (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).map_isConj hconj_c
  refine ⟨(conjRotation (-α * Real.pi) 0 : PSL(2, ℝ)), ?_,
    (conjRotation (-β * Real.pi) tStar : PSL(2, ℝ)), ?_,
    ((P tStar : SL(2, ℝ)) : PSL(2, ℝ))⁻¹, ?_, ?_⟩
  · rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj,
      pslRot_coe, conjRotation_zero_right]
  · rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj,
      pslRot_coe]
    exact (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).map_isConj
      (isConj_conjRotation_rotation (-β * Real.pi) tStar)
  · rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj,
      ← inv_inv (pslRot (γ : AddCircle (1 : ℝ)))]
    exact TauCeti.isConj_inv_iff.mpr hconj_psl
  · dsimp only [P]; rw [QuotientGroup.mk_mul, mul_inv_cancel]

/-- Orevkov's criterion for triple products of elliptic conjugacy classes in `PSL(2, ℝ)`, stated
for representatives `α, β, γ ∈ (0, 1)`. -/
theorem one_mem_prod_pslRotClass_coe_iff {α β γ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : PSL(2, ℝ)) ∈
        {w | ∃ x ∈ (pslRotClass (α : AddCircle (1 : ℝ))).carrier,
          ∃ y ∈ (pslRotClass (β : AddCircle (1 : ℝ))).carrier,
          ∃ z ∈ (pslRotClass (γ : AddCircle (1 : ℝ))).carrier, x * y * z = w} ↔
      ¬ (1 < α + β + γ ∧ α + β + γ < 2) := by
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, hxyz⟩ ⟨hlo, hhi⟩
    obtain ⟨t, ht⟩ := exists_conjRotation_of_mem_prod hx hy hz hxyz
    obtain ⟨q, hq⟩ := isConj_iff.mp ht
    induction q using QuotientGroup.induction_on with | _ g =>
    rw [pslRot_coe] at hq
    simp only [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at hq
    rw [rotation_inv, show -(-γ * Real.pi) = γ * Real.pi by ring, mk_eq_mk_iff] at hq
    rcases hq with hq | hq
    · exact orevkov_forward_lift_pos hα hβ hγ hhi
        (by rw [neg_neg]; exact isConj_iff.mpr ⟨g, hq.symm⟩)
    · have hrot_neg : -(rotation (γ * Real.pi)) = rotation (-(1 - γ) * Real.pi) := by
        have h := neg_rotation_neg_mul_pi (1 - γ)
        rw [show -((1 - γ) - 1) * Real.pi = γ * Real.pi by ring] at h
        exact neg_eq_iff_eq_neg.mpr h.symm
      exact orevkov_forward_lift_neg hα hβ hγ hlo
        (by rw [← hrot_neg]; exact isConj_iff.mpr ⟨g, neg_eq_iff_eq_neg.mp hq.symm⟩)
  · intro hnot
    rcases lt_trichotomy (α + β + γ) 1 with hlt1 | heq1 | hgt1
    · exact exists_one_mem_prod_of_sum_lt_one hα hβ hγ hlt1
    · refine ⟨pslRot (α : AddCircle (1 : ℝ)),
        by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk,
        pslRot (β : AddCircle (1 : ℝ)),
        by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk,
        pslRot (γ : AddCircle (1 : ℝ)),
        by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk, ?_⟩
      rw [← pslRot_add, ← pslRot_add, ← AddCircle.coe_add, ← AddCircle.coe_add, heq1,
        pslRot_coe, show -(1 : ℝ) * Real.pi = ((-1 : ℤ) : ℝ) * Real.pi by norm_num,
        mk_rotation_int_mul_pi]
    · have hge2 : 2 ≤ α + β + γ := by
        by_contra hlt2
        exact hnot ⟨hgt1, not_le.mp hlt2⟩
      rcases eq_or_lt_of_le hge2 with heq2 | hgt2
      · refine ⟨pslRot (α : AddCircle (1 : ℝ)),
          by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk,
          pslRot (β : AddCircle (1 : ℝ)),
          by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk,
          pslRot (γ : AddCircle (1 : ℝ)),
          by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk, ?_⟩
        rw [← pslRot_add, ← pslRot_add, ← AddCircle.coe_add, ← AddCircle.coe_add, ← heq2,
          pslRot_coe, show -(2 : ℝ) * Real.pi = ((-2 : ℤ) : ℝ) * Real.pi by norm_num,
          mk_rotation_int_mul_pi]
      · have h1γ : 1 - γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
        have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
        have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        obtain ⟨u, hu, v, hv, w, hw, huvw⟩ :=
          exists_one_mem_prod_of_sum_lt_one h1γ h1β h1α (by linarith)
        have hmem_inv {t : ℝ} {x : PSL(2, ℝ)}
            (hx : x ∈ (pslRotClass ((1 - t : ℝ) : AddCircle (1 : ℝ))).carrier) :
            x⁻¹ ∈ (pslRotClass (t : AddCircle (1 : ℝ))).carrier := by
          rw [← ConjClasses.mem_carrier_inv_iff, ← pslRotClass_neg, ← AddCircle.coe_neg]
          have hsub : ((1 - t : ℝ) : AddCircle (1 : ℝ)) = ((-t : ℝ) : AddCircle (1 : ℝ)) := by
            rw [show (1 - t : ℝ) = -t + 1 by ring, AddCircle.coe_add_period]
          rwa [← hsub]
        refine ⟨w⁻¹, hmem_inv hw, v⁻¹, hmem_inv hv, u⁻¹, hmem_inv hu, ?_⟩
        calc
          w⁻¹ * v⁻¹ * u⁻¹ = (u * v * w)⁻¹ := by group
          _ = 1 := by rw [huvw, inv_one]

/-- Orevkov's criterion for triple products of elliptic conjugacy classes:
for nonzero `a, b, c : AddCircle (1 : ℝ)` with `(0, 1)` representatives `α, β, γ`,
`1 ∈ C_a C_b C_c` if and only if `¬ (1 < α + β + γ ∧ α + β + γ < 2)`. -/
theorem one_mem_prod_pslRotClass_iff {a b c : AddCircle (1 : ℝ)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (1 : PSL(2, ℝ)) ∈
        {w | ∃ x ∈ (pslRotClass a).carrier,
          ∃ y ∈ (pslRotClass b).carrier,
          ∃ z ∈ (pslRotClass c).carrier, x * y * z = w} ↔
      ¬ (1 < (AddCircle.equivIco (1 : ℝ) 0 a : ℝ) + (AddCircle.equivIco (1 : ℝ) 0 b : ℝ) +
          (AddCircle.equivIco (1 : ℝ) 0 c : ℝ) ∧
        (AddCircle.equivIco (1 : ℝ) 0 a : ℝ) + (AddCircle.equivIco (1 : ℝ) 0 b : ℝ) +
          (AddCircle.equivIco (1 : ℝ) 0 c : ℝ) < 2) := by
  have ha_mem := equivIco_mem_Ioo_of_ne_zero ha
  have hb_mem := equivIco_mem_Ioo_of_ne_zero hb
  have hc_mem := equivIco_mem_Ioo_of_ne_zero hc
  have hiff := one_mem_prod_pslRotClass_coe_iff ha_mem hb_mem hc_mem
  rwa [AddCircle.coe_equivIco, AddCircle.coe_equivIco, AddCircle.coe_equivIco] at hiff

/-! ### Thompson's commutator theorem for `PSL(2, ℝ)` -/

private noncomputable def commutatorWitnessA : SL(2, ℝ) :=
  ⟨!![2, 0; 0, (2 : ℝ)⁻¹], by norm_num [Matrix.det_fin_two_of]⟩

private noncomputable def commutatorWitnessB (z : ℝ) : SL(2, ℝ) :=
  ⟨!![1, 1; z, 1 + z], by rw [Matrix.det_fin_two_of]; ring⟩

private lemma trace_commutatorElement_witness (t : ℝ) :
    ((⁅commutatorWitnessA, commutatorWitnessB ((2 - t) * (4 / 9))⁆ : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace = t := by
  have hsub := Matrix.SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two
    commutatorWitnessA (commutatorWitnessB ((2 - t) * (4 / 9)))
  have hdet : ((commutatorWitnessA : Matrix (Fin 2) (Fin 2) ℝ) *
      (commutatorWitnessB ((2 - t) * (4 / 9)) : Matrix (Fin 2) (Fin 2) ℝ) -
      (commutatorWitnessB ((2 - t) * (4 / 9)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (commutatorWitnessA : Matrix (Fin 2) (Fin 2) ℝ)).det = 2 - t := by
    rw [Matrix.det_fin_two]
    simp [commutatorWitnessA, commutatorWitnessB]
    ring
  rw [hdet] at hsub
  linarith

private lemma commutatorElement_eq_of_isConj {G : Type*} [Group G] {x y : G}
    (h : IsConj x y) (hx : ∃ u v : G, ⁅u, v⁆ = x) : ∃ u v : G, ⁅u, v⁆ = y := by
  rw [isConj_iff] at h
  obtain ⟨p, rfl⟩ := h
  obtain ⟨u, v, rfl⟩ := hx
  refine ⟨p * u * p⁻¹, p * v * p⁻¹, ?_⟩
  simp only [commutatorElement_def]
  group

private lemma mk_commutatorElement_sl (U V : SL(2, ℝ)) :
    ((⁅U, V⁆ : SL(2, ℝ)) : PSL(2, ℝ)) = ⁅(U : PSL(2, ℝ)), (V : PSL(2, ℝ))⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]

private lemma exists_commutatorElement_of_two_lt_trace {M : SL(2, ℝ)}
    (hM : 2 < (M : Matrix (Fin 2) (Fin 2) ℝ).trace) :
    ∃ u v : SL(2, ℝ), ⁅u, v⁆ = M := by
  let C := ⁅commutatorWitnessA,
    commutatorWitnessB ((2 - (M : Matrix (Fin 2) (Fin 2) ℝ).trace) * (4 / 9))⁆
  have htrC : (C : Matrix (Fin 2) (Fin 2) ℝ).trace = (M : Matrix (Fin 2) (Fin 2) ℝ).trace :=
    trace_commutatorElement_witness _
  exact commutatorElement_eq_of_isConj (isConj_of_trace_eq_of_two_lt_trace (htrC ▸ hM) htrC)
    ⟨commutatorWitnessA, commutatorWitnessB _, rfl⟩

/-- Every element of `PSL(2, ℝ)` is a commutator. -/
theorem exists_commutatorElement_eq (g : PSL(2, ℝ)) :
    ∃ u v : PSL(2, ℝ), ⁅u, v⁆ = g := by
  induction g using QuotientGroup.induction_on with | _ M =>
  rcases lt_trichotomy |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · let C := ⁅commutatorWitnessA,
      commutatorWitnessB ((2 - (M : Matrix (Fin 2) (Fin 2) ℝ).trace) * (4 / 9))⁆
    have htrC : (C : Matrix (Fin 2) (Fin 2) ℝ).trace = (M : Matrix (Fin 2) (Fin 2) ℝ).trace :=
      trace_commutatorElement_witness _
    obtain ⟨α, ⟨hα_mem, _, hM_conj⟩, _⟩ := existsUnique_isConj_rotation_of_abs_trace_lt_two hlt
    obtain ⟨β, ⟨hβ_mem, _, hC_conj⟩, _⟩ :=
      existsUnique_isConj_rotation_of_abs_trace_lt_two (by rwa [htrC])
    have htr_rot : Real.cos (α * Real.pi) = Real.cos (β * Real.pi) := by
      obtain ⟨p, hp⟩ := isConj_iff.mp hM_conj; obtain ⟨q, hq⟩ := isConj_iff.mp hC_conj
      have h1 := congrArg (fun X : SL(2, ℝ) ↦ (X : Matrix (Fin 2) (Fin 2) ℝ).trace) hp
      have h2 := congrArg (fun X : SL(2, ℝ) ↦ (X : Matrix (Fin 2) (Fin 2) ℝ).trace) hq
      rw [trace_conj_sl2, trace_rotation_neg_mul_pi] at h1 h2; linarith
    rcases abs_eq_abs.mp (abs_eq_abs_of_cos_mul_pi_eq hα_mem hβ_mem htr_rot) with hαβ | hαβ
    · obtain ⟨U, V, hUV⟩ := commutatorElement_eq_of_isConj (hC_conj.trans (hαβ ▸ hM_conj.symm))
        ⟨commutatorWitnessA, commutatorWitnessB _, rfl⟩
      exact ⟨(U : PSL(2, ℝ)), (V : PSL(2, ℝ)), by rw [← mk_commutatorElement_sl, hUV]⟩
    · have hCinv_conj : IsConj C⁻¹ (rotation (-α * Real.pi)) := by
        rw [hαβ, show -(-β) * Real.pi = -(-β * Real.pi) by ring, ← rotation_inv]
        exact TauCeti.isConj_inv_iff.mpr hC_conj
      have hCinv_comm :
          ⁅commutatorWitnessB ((2 - (M : Matrix (Fin 2) (Fin 2) ℝ).trace) * (4 / 9)),
            commutatorWitnessA⁆ = C⁻¹ := by dsimp only [C]; simp only [commutatorElement_def]; group
      obtain ⟨U, V, hUV⟩ := commutatorElement_eq_of_isConj (hCinv_conj.trans hM_conj.symm)
        ⟨commutatorWitnessB _, commutatorWitnessA, hCinv_comm⟩
      exact ⟨(U : PSL(2, ℝ)), (V : PSL(2, ℝ)), by rw [← mk_commutatorElement_sl, hUV]⟩
  · have hsq4 : (M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
      rw [← sq_abs (M : Matrix (Fin 2) (Fin 2) ℝ).trace, heq]; norm_num
    rcases eq_one_or_isParabolic_of_trace_sq_eq_four hsq4 with hone | hpar
    · exact ⟨1, 1, by simp [hone]⟩
    · obtain ⟨σ, x, _, hσ⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hpar
      have hcomm_sl := Matrix.SpecialLinearGroup.commutatorElement_diag2n_transvection
        (zero_ne_one' (Fin 2)) (2 : ℝ) (by norm_num) (x / 3)
      rw [show x / 3 * ((2 : ℝ) ^ 2 - 1) = x by ring] at hcomm_sl
      have hcomm_psl : ⁅(Matrix.SpecialLinearGroup.diag2n (zero_ne_one' (Fin 2)) (2 : ℝ)
            (by norm_num) : PSL(2, ℝ)),
          (Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (x / 3) : PSL(2, ℝ))⁆ =
          upperRightHom x := by rw [← mk_commutatorElement_sl, hcomm_sl, upperRightHom_apply]
      exact commutatorElement_eq_of_isConj (isConj_iff.mpr ⟨σ, hσ.symm⟩) ⟨_, _, hcomm_psl⟩
  · rcases lt_abs.mp hgt with hpos | hneg
    · obtain ⟨U, V, hUV⟩ := exists_commutatorElement_of_two_lt_trace hpos
      exact ⟨(U : PSL(2, ℝ)), (V : PSL(2, ℝ)), by rw [← mk_commutatorElement_sl, hUV]⟩
    · have hpos : 2 < ((-M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]; exact hneg
      obtain ⟨U, V, hUV⟩ := exists_commutatorElement_of_two_lt_trace hpos
      exact ⟨(U : PSL(2, ℝ)), (V : PSL(2, ℝ)), by rw [← mk_commutatorElement_sl, hUV, mk_neg]⟩

end Papers.arxiv_2505_06130
