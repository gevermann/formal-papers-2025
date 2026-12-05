module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogGaussianDeriv
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_04197.ChapmanEnskogShearTimeDeriv

/-!
# Spatial-Derivative Commutation on the Smooth Compressible Shear-Flow Profile

`dxCoord 1` integrability and differentiation-under-the-integral commutation lemmas on the smooth
compressible Couette/shear-flow profile `(shearContRho, shearContU, shearContT)` of
`arXiv:2510.04197v2`, both for the equilibrium distributions `(f₀, g₀)` and for the first-order
streaming fields `(Sf, Sg)`.

## Main results

- `dxCoord_one_mul_fEq_shearCont`, `dxCoord_coord3_mul_fEq_shearCont`,
  `dxCoord_one_mul_energyIntegrand_shearCont`, `dxCoord_coord2_mul_energyIntegrand_shearCont`:
  spatial derivative integrability and integral commutation for `(f₀, g₀)` when `0 < 2 + y 1`.
- `dxCoord_zero_shearSf`, `dxCoord_zero_shearSg`: vanishing of `dxCoord 0` on `Sf` and `Sg`.
- `dxCoord_one_mul_shearSf`, `dxCoord_one_mul_shearEnergy1`: second-order `dxCoord 1`
  integrability and integral commutation for `(Sf, Sg)` when `0 < 2 + y 1`.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

private lemma dxCoord_comp_coord1 {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ} {g' : ℝ}
    (hF : ∀ y, F (t₁, t₂, y) = G (y 1)) (hG : HasDerivAt G g' (x 1)) (α : Fin 2) :
    dxCoord α F t₁ t₂ x = if α = 1 then g' else 0 := by
  rw [dxCoord_apply,
    show (fun y ↦ F (t₁, t₂, y)) = G ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) from
      funext hF,
    (hG.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).fderiv,
    smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl <;> simp

private lemma two_add_pos_on_ball {s₀ : ℝ} (hs₀ : 0 < 2 + s₀) :
    ∀ s ∈ ball s₀ ((2 + s₀) / 2), 0 < 2 + s := fun s hs ↦ by
  rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]

private lemma two_add_pos_on_space_ball {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1)
    {y' : EuclideanSpace ℝ (Fin 2)} (hy' : y' ∈ ball y ((2 + y 1) / 2)) :
    0 < 2 + y' 1 := by
  have hsq : (y' 1 - y 1) ^ 2 ≤ ‖y' - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
    linarith [sq_nonneg (y' 0 - y 0)]
  have hlt : ‖y' - y‖ < (2 + y 1) / 2 := by simpa [dist_eq_norm] using hy'
  have h1 : |y' 1 - y 1| < (2 + y 1) / 2 :=
    abs_lt_of_sq_lt_sq (hsq.trans_lt (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero))
      (by positivity)
  linarith [(abs_lt.mp h1).1]

private lemma hasDerivAt_inv_two_add_pow (k : ℕ) {s : ℝ} (hs : 2 + s ≠ 0) :
    HasDerivAt (fun r ↦ ((2 + r) ^ k)⁻¹) (-(k : ℝ) * ((2 + s) ^ (k + 1))⁻¹) s := by
  have h1 : HasDerivAt (fun r ↦ (2 + r) ^ k) ((k : ℝ) * (2 + s) ^ (k - 1)) s := by
    have hadd : HasDerivAt (fun r : ℝ ↦ 2 + r) 1 s :=
      ((hasDerivAt_const s (2 : ℝ)).add (hasDerivAt_id s)).congr_deriv (zero_add 1)
    simpa only [mul_one, Function.comp_def] using (hasDerivAt_pow k (2 + s)).comp s hadd
  refine (h1.inv (pow_ne_zero k hs)).congr_deriv ?_
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_one_sub_one, pow_succ]; field_simp [hs]

private lemma continuousOn_inv_two_add_pow (k : ℕ) {s₀ : ℝ} (hs₀ : 0 < 2 + s₀) :
    ContinuousOn (fun s ↦ ((2 + s) ^ k)⁻¹) (ball s₀ ((2 + s₀) / 2)) :=
  ContinuousOn.inv₀ (by fun_prop) fun s hs ↦
    pow_ne_zero k (two_add_pos_on_ball hs₀ s hs).ne'

private def shearAx (s : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ((2 + s) ^ 2)⁻¹
private def shearAx' (s : ℝ) : ℝ := -(Real.pi)⁻¹ * ((2 + s) ^ 3)⁻¹

private lemma hasDerivAt_shearAx {s : ℝ} (hs : 2 + s ≠ 0) :
    HasDerivAt shearAx (shearAx' s) s := by
  refine ((hasDerivAt_inv_two_add_pow 2 hs).const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
  dsimp only [shearAx']; norm_num; ring

private lemma shearCont_x_slice (μ₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    shearContRho (0, 0, y) = (2 + y 1)⁻¹ ∧
    shearContU (0, 0, y) = WithLp.toLp 2 ![y 1, 0] ∧
    shearContT μ₀ (0, 0, y) = 2 + y 1 := by
  simp [shearContRho_apply, shearContU_apply, shearContT_apply]

private lemma shearAx_fEq_slice (μ₀ : ℝ) (p q : ℕ) (y v : EuclideanSpace ℝ (Fin 2)) :
    (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ (0, 0, y) v =
      gaussTerm shearAx id (fun r ↦ 2 + r) p q (y 1) v := by
  rcases shearCont_x_slice μ₀ y with ⟨hρ, hu, hT⟩
  rw [shearF0_apply, hρ, hu, hT]
  refine (fEq_eq_gaussTerm p q (fun r ↦ (2 + r)⁻¹) id (fun r ↦ 2 + r) (y 1) v).trans ?_
  simp only [gaussTerm_apply, shearAx, id_eq, sq, div_eq_mul_inv, mul_inv]; ring

private lemma shearCont_fEq_diff_x (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y' ↦ shearF0 μ₀ (0, 0, y') v) y := by
  have hTx : HasDerivAt (fun r : ℝ ↦ 2 + r) 1 (y 1) := (hasDerivAt_id (y 1)).const_add (2 : ℝ)
  have h0 := hasDerivAt_gaussTerm (a := shearAx) (b := id) (T := fun r ↦ 2 + r)
    (a' := shearAx') (b' := fun _ ↦ 1) (T' := fun _ ↦ 1) 0 0 hy.ne'
    (hasDerivAt_shearAx hy.ne') (hasDerivAt_id (y 1)) hTx v
  rw [show (fun y' ↦ shearF0 μ₀ (0, 0, y') v) =
      fun y' ↦ gaussTerm shearAx id (fun r ↦ 2 + r) 0 0 (y' 1) v from
    funext fun y' ↦ by simpa only [pow_zero, one_mul] using shearAx_fEq_slice μ₀ 0 0 y' v]
  exact (h0.comp_hasFDerivAt y
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).differentiableAt

private lemma shearCont_T_diff_x (μ₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y' : EuclideanSpace ℝ (Fin 2) ↦ shearContT μ₀ (0, 0, y')) y := by
  rw [show (fun y' : EuclideanSpace ℝ (Fin 2) ↦ shearContT μ₀ (0, 0, y')) =
      fun y' ↦ 2 + y' 1 from funext fun y' ↦ (shearCont_x_slice μ₀ y').2.2]
  exact (differentiableAt_const (2 : ℝ)).add
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt

private lemma dxCoord_one_shearCont_T (μ₀ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxCoord 1 (fun z ↦ shearContT μ₀ z) 0 0 y = 1 := by
  have hdx := dxCoord_comp_coord1 (F := fun z ↦ shearContT μ₀ z) (t₁ := 0) (t₂ := 0) (x := y)
    (G := fun r ↦ 2 + r) (fun y' ↦ (shearCont_x_slice μ₀ y').2.2)
    ((hasDerivAt_id (y 1)).const_add (2 : ℝ)) 1
  simpa using hdx

private lemma dxCoord_one_energyIntegrand_eq (split : EnergySplit)
    {f g : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (v : EuclideanSpace ℝ (Fin 2))
    (hf : DifferentiableAt ℝ (fun y' ↦ f (0, 0, y') v) y)
    (hg : DifferentiableAt ℝ (fun y' ↦ g (0, 0, y') v) y) :
    energyIntegrand split (fun w ↦ dxCoord 1 (fun z ↦ f z w) 0 0 y)
        (fun w ↦ dxCoord 1 (fun z ↦ g z w) 0 0 y) v =
      dxCoord 1 (fun z ↦ energyIntegrand split (f z) (g z) v) 0 0 y := by
  cases split
  · simp only [energyIntegrand_totalEnergy]
  · simp only [energyIntegrand_internalNonTranslational]
    rw [dxCoord_add 1 hg (hf.const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2)),
      dxCoord_const_mul 1 ((1 / 2 : ℝ) * ‖v‖ ^ 2) hf]

private lemma energyIntegrand_dxCoord1_shearCont_pt (split : EnergySplit) (μ₀ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1) (v : EuclideanSpace ℝ (Fin 2)) :
    energyIntegrand split (fun w ↦ dxCoord 1 (fun z ↦ shearF0 μ₀ z w) 0 0 y)
        (fun w ↦ dxCoord 1 (fun z ↦ shearG0 split μ₀ z w) 0 0 y) v =
      (2 + y 1) * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y + shearF0 μ₀ (0, 0, y) v +
      (1 / 2 : ℝ) * (v 0) ^ 2 * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y +
      (1 / 2 : ℝ) * (v 1) ^ 2 * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y := by
  have hf_d := shearCont_fEq_diff_x μ₀ hy v
  have hT_d := shearCont_T_diff_x μ₀ y
  have hT_dx := dxCoord_one_shearCont_T μ₀ y
  have hT_val : shearContT μ₀ (0, 0, y) = 2 + y 1 := (shearCont_x_slice μ₀ y).2.2
  have d0 := (hT_d.add (differentiableAt_const ((1 / 2 : ℝ) * (v 0) ^ 2))).add
    (differentiableAt_const ((1 / 2 : ℝ) * (v 1) ^ 2))
  have hEd : DifferentiableAt ℝ (fun y' ↦ energyIntegrand split (shearF0 μ₀ (0, 0, y'))
      (shearG0 split μ₀ (0, 0, y')) v) y := by
    simp_rw [energyIntegrand_shearCont_eq]; exact d0.mul hf_d
  have hGd : DifferentiableAt ℝ (fun y' ↦ shearG0 split μ₀ (0, 0, y') v) y := by
    cases split
    · rw [show (fun y' ↦ shearG0 .totalEnergy μ₀ (0, 0, y') v) =
          fun y' ↦ energyIntegrand .totalEnergy (shearF0 μ₀ (0, 0, y'))
            (shearG0 .totalEnergy μ₀ (0, 0, y')) v from
        funext fun y' ↦ (energyIntegrand_totalEnergy _ _ v).symm]
      exact hEd
    · rw [show (fun y' ↦ shearG0 .internalNonTranslational μ₀ (0, 0, y') v) =
          fun y' ↦ energyIntegrand .internalNonTranslational (shearF0 μ₀ (0, 0, y'))
            (shearG0 .internalNonTranslational μ₀ (0, 0, y')) v -
            ((1 / 2 : ℝ) * ‖v‖ ^ 2) * shearF0 μ₀ (0, 0, y') v from
        funext fun y' ↦ by rw [energyIntegrand_internalNonTranslational]; ring]
      exact hEd.sub (hf_d.const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2))
  rw [dxCoord_one_energyIntegrand_eq split (f := shearF0 μ₀) (g := shearG0 split μ₀) v hf_d hGd,
    dxCoord_congr 1 (G := fun z ↦ (shearContT μ₀ z + (1 / 2 : ℝ) * (v 0) ^ 2 +
      (1 / 2 : ℝ) * (v 1) ^ 2) * shearF0 μ₀ z v)
      (fun y' ↦ energyIntegrand_shearCont_eq split μ₀ (0, 0, y') v),
    dxCoord_mul 1 d0 hf_d,
    dxCoord_add 1 (hT_d.add (differentiableAt_const ((1 / 2 : ℝ) * (v 0) ^ 2)))
      (differentiableAt_const ((1 / 2 : ℝ) * (v 1) ^ 2)),
    dxCoord_add 1 hT_d (differentiableAt_const ((1 / 2 : ℝ) * (v 0) ^ 2)),
    dxCoord_const, dxCoord_const, add_zero, add_zero, hT_dx, hT_val]
  ring

private lemma dxCoord_one_mul_fEq_shearCont_aux (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < 2 + y 1) (p q : ℕ) :
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y) ∧
    (∫ v, (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y =
      dxCoord 1 (fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v) 0 0 y) ∧
    DifferentiableAt ℝ (fun y' ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ (0, 0, y') v) y := by
  have hr : 0 < (2 + y 1) / 2 := half_pos hy
  have hT_pos := two_add_pos_on_ball hy
  have hTx : ∀ s, HasDerivAt (fun r : ℝ ↦ 2 + r) 1 s := fun s ↦
    ((hasDerivAt_const s (2 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
  have hd_int := hasDerivAt_integral_gaussTerm_on_ball (a := shearAx) (b := id)
    (T := fun r ↦ 2 + r) (a' := shearAx') (b' := fun _ ↦ 1) (T' := fun _ ↦ 1) p q hr hT_pos
    (fun s hs ↦ hasDerivAt_shearAx (hT_pos s hs).ne') (fun s _ ↦ hasDerivAt_id s)
    (fun s _ ↦ hTx s) ((continuousOn_inv_two_add_pow 3 hy).const_mul (-(Real.pi)⁻¹))
    continuousOn_const continuousOn_const
  have hpt : ∀ v, (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y =
      gaussTermDeriv shearAx id (fun r ↦ 2 + r) shearAx' (fun _ ↦ 1) (fun _ ↦ 1)
        p q (y 1) v := fun v ↦ by
    have hderiv0 := hasDerivAt_gaussTerm (a := shearAx) (b := id) (T := fun r ↦ 2 + r)
      (a' := shearAx') (b' := fun _ ↦ 1) (T' := fun _ ↦ 1) 0 0 hy.ne'
      (hasDerivAt_shearAx hy.ne') (hasDerivAt_id (y 1)) (hTx (y 1)) v
    have hdx := dxCoord_comp_coord1 (F := fun z ↦ shearF0 μ₀ z v) (t₁ := 0) (t₂ := 0) (x := y)
      (G := fun r ↦ gaussTerm shearAx id (fun s ↦ 2 + s) 0 0 r v)
      (fun y' ↦ by simpa only [pow_zero, one_mul] using shearAx_fEq_slice μ₀ 0 0 y' v) hderiv0 1
    simp only [ite_true] at hdx
    rw [hdx, mul_gaussTermDeriv, zero_add, zero_add]
  have hint_eq : ∀ y', (∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ (0, 0, y') v) =
      ∫ v, gaussTerm shearAx id (fun s ↦ 2 + s) p q (y' 1) v := fun y' ↦
    integral_congr_ae (Eventually.of_forall fun v ↦ shearAx_fEq_slice μ₀ p q y' v)
  refine ⟨hd_int.1.congr (Eventually.of_forall fun v ↦ (hpt v).symm), ?_, ?_⟩
  · simp_rw [hpt]
    simpa only [ite_true] using
      (dxCoord_comp_coord1 (F := fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v)
        (t₁ := 0) (t₂ := 0) (x := y) hint_eq hd_int.2 1).symm
  · rw [show (fun y' ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ (0, 0, y') v) =
        fun y' ↦ (fun r ↦ ∫ v, gaussTerm shearAx id (fun s ↦ 2 + s) p q r v) (y' 1) from
      funext hint_eq]
    exact (hd_int.2.comp_hasFDerivAt y
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).differentiableAt

/-- `dxCoord 1` integrability and commutation for `(v 0)^p * (v 1)^q * fEq` at `(0, 0, y)`
for all `y` with `0 < 2 + y 1`. -/
theorem dxCoord_one_mul_fEq_shearCont (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < 2 + y 1) (p q : ℕ) :
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q * dxCoord 1
      (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y) ∧
    ∫ v, (v 0) ^ p * (v 1) ^ q * dxCoord 1
      (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y =
      dxCoord 1 (fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q *
        fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y :=
  ⟨(dxCoord_one_mul_fEq_shearCont_aux μ₀ hy p q).1,
    (dxCoord_one_mul_fEq_shearCont_aux μ₀ hy p q).2.1⟩

private lemma dxCoord_coord3_one_helper (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < 2 + y 1) (α β : Fin 2) (p q : ℕ)
    (hpq : ∀ v : EuclideanSpace ℝ (Fin 2), v 1 * (v α * v β) = (v 0) ^ p * (v 1) ^ q) :
    Integrable (fun v ↦ v 1 * (v α * v β * dxCoord 1
      (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y)) ∧
    ∫ v, v 1 * (v α * v β * dxCoord 1
      (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y) =
      dxCoord 1 (fun z ↦ ∫ v, v α * v β * v 1 *
        fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y := by
  have heq1 : (fun v ↦ v 1 * (v α * v β * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y)) =
      fun v ↦ (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y :=
    funext fun v ↦ by rw [← mul_assoc, hpq]
  have heq2 : ∀ z, (fun v ↦ v α * v β * v 1 * shearF0 μ₀ z v) =
      fun v ↦ (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v := fun z ↦
    funext fun v ↦ by rw [mul_comm (v α * v β) (v 1), hpq]
  simp only [heq1, heq2]
  exact dxCoord_one_mul_fEq_shearCont μ₀ hy p q

/-- Coordinate-indexed `dxCoord` integrability and commutation for `v γ * v α * v β * fEq`
at `(0, 0, y)` for all `y` with `0 < 2 + y 1`. -/
theorem dxCoord_coord3_mul_fEq_shearCont (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < 2 + y 1) (α β γ : Fin 2) :
    Integrable (fun v ↦ v γ * (v α * v β * dxCoord γ
      (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y)) ∧
    ∫ v, v γ * (v α * v β * dxCoord γ
      (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y) =
      dxCoord γ (fun z ↦ ∫ v, v α * v β * v γ *
        fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 y := by
  rcases (by omega : γ = 0 ∨ γ = 1) with rfl | rfl
  · refine ⟨by
      simp only [dxCoord_zero_fEq_shearCont, mul_zero]
      exact integrable_zero (EuclideanSpace ℝ (Fin 2)) ℝ volume, ?_⟩
    simp only [dxCoord_zero_fEq_shearCont, mul_zero, integral_zero]
    exact (dxCoord_zero_of_depends_on_coord1 (G := fun r ↦ ∫ v, v α * v β * v 0 *
        fEq 2 (2 + r)⁻¹ (WithLp.toLp 2 ![r, 0]) 1 (2 + r) v)
      (fun y' ↦ integral_congr_ae (Eventually.of_forall fun v ↦ by
        rcases shearCont_x_slice μ₀ y' with ⟨hρ, hu, hT⟩; rw [hρ, hu, hT]))).symm
  · rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl <;>
    rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl
    · exact dxCoord_coord3_one_helper μ₀ hy 0 0 2 1 fun v ↦ by ring
    · exact dxCoord_coord3_one_helper μ₀ hy 0 1 1 2 fun v ↦ by ring
    · exact dxCoord_coord3_one_helper μ₀ hy 1 0 1 2 fun v ↦ by ring
    · exact dxCoord_coord3_one_helper μ₀ hy 1 1 0 3 fun v ↦ by ring

/-- `dxCoord 1` integrability and commutation for `(v 0)^p * (v 1)^q * energyIntegrand`
at `(0, 0, y)` for all `y` with `0 < 2 + y 1`. -/
theorem dxCoord_one_mul_energyIntegrand_shearCont (split : EnergySplit) (μ₀ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1) (p q : ℕ) :
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q * energyIntegrand split
      (fun w ↦ dxCoord 1 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1
        (shearContT μ₀ z) w) 0 0 y)
      (fun w ↦ dxCoord 1 (fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2
        (shearContT μ₀ z) w) 0 0 y) v) ∧
    ∫ v, (v 0) ^ p * (v 1) ^ q * energyIntegrand split
      (fun w ↦ dxCoord 1 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1
        (shearContT μ₀ z) w) 0 0 y)
      (fun w ↦ dxCoord 1 (fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2
        (shearContT μ₀ z) w) 0 0 y) v =
      dxCoord 1 (fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * energyIntegrand split
        (fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z))
        (gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z)) v) 0 0 y := by
  have hpq := dxCoord_one_mul_fEq_shearCont_aux μ₀ hy p q
  have hp2q := dxCoord_one_mul_fEq_shearCont_aux μ₀ hy (p + 2) q
  have hpq2 := dxCoord_one_mul_fEq_shearCont_aux μ₀ hy p (q + 2)
  have hf_y_int := integrable_shearF0 μ₀ (by rw [(shearCont_x_slice μ₀ y).2.2]; exact hy) p q
  have hT_diff := shearCont_T_diff_x μ₀ y
  have hT_dx := dxCoord_one_shearCont_T μ₀ y
  have hT_val : shearContT μ₀ (0, 0, y) = 2 + y 1 := (shearCont_x_slice μ₀ y).2.2
  have hpt : ∀ v, (v 0) ^ p * (v 1) ^ q * energyIntegrand split
      (fun w ↦ dxCoord 1 (fun z ↦ shearF0 μ₀ z w) 0 0 y)
      (fun w ↦ dxCoord 1 (fun z ↦ shearG0 split μ₀ z w) 0 0 y) v =
      (2 + y 1) * ((v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y) +
      ((v 0) ^ p * (v 1) ^ q * shearF0 μ₀ (0, 0, y) v) +
      (1 / 2 : ℝ) * ((v 0) ^ (p + 2) * (v 1) ^ q * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y) +
      (1 / 2 : ℝ) * ((v 0) ^ p * (v 1) ^ (q + 2) * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y) :=
    fun v ↦ by rw [energyIntegrand_dxCoord1_shearCont_pt split μ₀ hy v, pow_add, pow_add]; ring
  have i1 := hpq.1.const_mul (2 + y 1); have i3 := hp2q.1.const_mul (1 / 2 : ℝ)
  have i4 := hpq2.1.const_mul (1 / 2 : ℝ)
  refine ⟨(((i1.add hf_y_int).add i3).add i4).congr (Eventually.of_forall fun v ↦ (hpt v).symm), ?_⟩
  simp_rw [hpt]
  rw [integral_add4 i1 hf_y_int i3 i4, integral_const_mul, integral_const_mul, integral_const_mul,
    hpq.2.1, hp2q.2.1, hpq2.2.1]
  have hrhs := dxCoord_congr_nhds 1 (t₁ := 0) (t₂ := 0) (x := y)
    (F := fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q *
      energyIntegrand split (shearF0 μ₀ z) (shearG0 split μ₀ z) v)
    (G := fun z ↦ shearContT μ₀ z * (∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ (p + 2) * (v 1) ^ q * shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ p * (v 1) ^ (q + 2) * shearF0 μ₀ z v))
    (eventually_of_mem (ball_mem_nhds y (half_pos hy)) fun y' hy' ↦
      integral_energyIntegrand_shearCont split μ₀
        (by rw [(shearCont_x_slice μ₀ y').2.2]; exact two_add_pos_on_space_ball hy hy') p q)
  have d1 := hT_diff.mul hpq.2.2; have d2 := hp2q.2.2.const_mul (1 / 2 : ℝ)
  have d3 := hpq2.2.2.const_mul (1 / 2 : ℝ)
  rw [hrhs, dxCoord_add 1 (d1.add d2) d3, dxCoord_add 1 d1 d2, dxCoord_mul 1 hT_diff hpq.2.2,
    dxCoord_const_mul 1 (1 / 2 : ℝ) hp2q.2.2, dxCoord_const_mul 1 (1 / 2 : ℝ) hpq2.2.2,
    hT_dx, hT_val]
  ring

/-- Coordinate-indexed `dxCoord` integrability and commutation for
`v α * v β * energyIntegrand` at `(0, 0, y)` for all `y` with `0 < 2 + y 1`. -/
theorem dxCoord_coord2_mul_energyIntegrand_shearCont (split : EnergySplit) (μ₀ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1) (α β : Fin 2) :
    Integrable (fun v ↦ v α * v β * energyIntegrand split
      (fun w ↦ dxCoord α (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1
        (shearContT μ₀ z) w) 0 0 y)
      (fun w ↦ dxCoord α (fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2
        (shearContT μ₀ z) w) 0 0 y) v) ∧
    ∫ v, v α * v β * energyIntegrand split
      (fun w ↦ dxCoord α (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1
        (shearContT μ₀ z) w) 0 0 y)
      (fun w ↦ dxCoord α (fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2
        (shearContT μ₀ z) w) 0 0 y) v =
      dxCoord α (fun z ↦ ∫ v, v α * v β * energyIntegrand split
        (fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z))
        (gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z)) v) 0 0 y := by
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl
  · have he0 : ∀ v, energyIntegrand split
        (fun w ↦ dxCoord 0 (fun z ↦ shearF0 μ₀ z w) 0 0 y)
        (fun w ↦ dxCoord 0 (fun z ↦ shearG0 split μ₀ z w) 0 0 y) v = 0 := fun v ↦ by
      cases split
      · simp only [energyIntegrand_totalEnergy, dxCoord_zero_gEq_shearCont]
      · simp only [energyIntegrand_internalNonTranslational, dxCoord_zero_fEq_shearCont,
          dxCoord_zero_gEq_shearCont, mul_zero, add_zero]
    refine ⟨by
      simp only [he0, mul_zero]
      exact integrable_zero (EuclideanSpace ℝ (Fin 2)) ℝ volume, ?_⟩
    simp only [he0, mul_zero, integral_zero]
    exact (dxCoord_zero_of_depends_on_coord1 (G := fun r ↦ ∫ v, v 0 * v β * energyIntegrand split
        (fEq 2 (2 + r)⁻¹ (WithLp.toLp 2 ![r, 0]) 1 (2 + r))
        (gEq split 2 (2 + r)⁻¹ (WithLp.toLp 2 ![r, 0]) 1 2 (2 + r)) v)
      (fun y' ↦ integral_congr_ae (Eventually.of_forall fun v ↦ by
        rcases shearCont_x_slice μ₀ y' with ⟨hρ, hu, hT⟩; rw [hρ, hu, hT]))).symm
  · rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl
    · have heq : ∀ v : EuclideanSpace ℝ (Fin 2), v 1 * v 0 = (v 0) ^ 1 * (v 1) ^ 1 :=
        fun v ↦ by ring
      simpa only [heq] using dxCoord_one_mul_energyIntegrand_shearCont split μ₀ hy 1 1
    · have heq : ∀ v : EuclideanSpace ℝ (Fin 2), v 1 * v 1 = (v 0) ^ 0 * (v 1) ^ 2 :=
        fun v ↦ by ring
      simpa only [heq] using dxCoord_one_mul_energyIntegrand_shearCont split μ₀ hy 0 2

private abbrev invTwoAdd (C : ℝ) (k p q : ℕ) (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gaussTerm (fun t ↦ C * ((2 + t) ^ k)⁻¹) id (fun t ↦ 2 + t) p q s v

private abbrev invTwoAddDeriv (C : ℝ) (k p q : ℕ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gaussTermDeriv (fun t ↦ C * ((2 + t) ^ k)⁻¹) id (fun t ↦ 2 + t)
    (fun t ↦ C * (-(k : ℝ) * ((2 + t) ^ (k + 1))⁻¹)) (fun _ ↦ 1) (fun _ ↦ 1) p q s v

private lemma hasDerivAt_integral_inv_two_add_gauss (C : ℝ) (k p q : ℕ) {s₀ : ℝ}
    (hs₀ : 0 < 2 + s₀) :
    (∀ s ∈ ball s₀ ((2 + s₀) / 2), ∀ v,
      HasDerivAt (fun t ↦ invTwoAdd C k p q t v) (invTwoAddDeriv C k p q s v) s) ∧
    Integrable (invTwoAddDeriv C k p q s₀) ∧
    HasDerivAt (fun s ↦ ∫ v, invTwoAdd C k p q s v)
      (∫ v, invTwoAddDeriv C k p q s₀ v) s₀ := by
  have hr : 0 < (2 + s₀) / 2 := half_pos hs₀
  have hT_pos := two_add_pos_on_ball hs₀
  have hTx : ∀ s, HasDerivAt (fun t : ℝ ↦ 2 + t) 1 s := fun s ↦
    ((hasDerivAt_const s (2 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
  have ha : ∀ s ∈ ball s₀ ((2 + s₀) / 2), HasDerivAt (fun t ↦ C * ((2 + t) ^ k)⁻¹)
      (C * (-(k : ℝ) * ((2 + s) ^ (k + 1))⁻¹)) s := fun s hs ↦
    (hasDerivAt_inv_two_add_pow k (hT_pos s hs).ne').const_mul C
  have hd := hasDerivAt_integral_gaussTerm_on_ball p q hr hT_pos ha
    (fun s _ ↦ hasDerivAt_id s) (fun s _ ↦ hTx s)
    (((continuousOn_inv_two_add_pow (k + 1) hs₀).const_mul (-(k : ℝ))).const_mul C)
    continuousOn_const continuousOn_const
  exact ⟨fun s hs v ↦ hasDerivAt_gaussTerm p q (hT_pos s hs).ne' (ha s hs)
    (hasDerivAt_id s) (hTx s) v, hd.1, hd.2⟩

private lemma shearAx_gaussDeriv {s₀ : ℝ} (hs₀ : 0 < 2 + s₀) (p q : ℕ) :
    let G : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s v ↦
      gaussTermDeriv shearAx id (fun r ↦ 2 + r) shearAx' (fun _ ↦ 1) (fun _ ↦ 1) p q s v
    (∀ v, DifferentiableAt ℝ (fun s ↦ G s v) s₀) ∧
    Integrable (fun v ↦ deriv (fun s ↦ G s v) s₀) ∧
    HasDerivAt (fun s ↦ ∫ v, G s v) (∫ v, deriv (fun s ↦ G s v) s₀) s₀ := by
  intro G
  have hr : 0 < (2 + s₀) / 2 := half_pos hs₀
  have hT_pos := two_add_pos_on_ball hs₀
  let t1 := invTwoAdd (-(Real.pi)⁻¹) 3 p q; let t2 := invTwoAdd (Real.pi)⁻¹ 4 p q
  let t3 := invTwoAdd (-(4 * Real.pi)⁻¹) 2 p q; let t4 := invTwoAdd (Real.pi)⁻¹ 4 (p + 1) q
  let t5 := invTwoAdd (4 * Real.pi)⁻¹ 4 (p + 2) q; let t6 := invTwoAdd (4 * Real.pi)⁻¹ 4 p (q + 2)
  let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
    invTwoAddDeriv (-(Real.pi)⁻¹) 3 p q s₀ v + invTwoAddDeriv (Real.pi)⁻¹ 4 p q s₀ v +
    invTwoAddDeriv (-(4 * Real.pi)⁻¹) 2 p q s₀ v +
    invTwoAddDeriv (Real.pi)⁻¹ 4 (p + 1) q s₀ v +
    invTwoAddDeriv (4 * Real.pi)⁻¹ 4 (p + 2) q s₀ v +
    invTwoAddDeriv (4 * Real.pi)⁻¹ 4 p (q + 2) s₀ v
  have h1 := hasDerivAt_integral_inv_two_add_gauss (-(Real.pi)⁻¹) 3 p q hs₀
  have h2 := hasDerivAt_integral_inv_two_add_gauss (Real.pi)⁻¹ 4 p q hs₀
  have h3 := hasDerivAt_integral_inv_two_add_gauss (-(4 * Real.pi)⁻¹) 2 p q hs₀
  have h4 := hasDerivAt_integral_inv_two_add_gauss (Real.pi)⁻¹ 4 (p + 1) q hs₀
  have h5 := hasDerivAt_integral_inv_two_add_gauss (4 * Real.pi)⁻¹ 4 (p + 2) q hs₀
  have h6 := hasDerivAt_integral_inv_two_add_gauss (4 * Real.pi)⁻¹ 4 p (q + 2) hs₀
  have hG_eq : ∀ s ∈ ball s₀ ((2 + s₀) / 2), ∀ v,
      G s v = t1 s v + t2 s v + t3 s v + t4 s v + t5 s v + t6 s v := fun s hs v ↦ by
    have hne : 2 + s ≠ 0 := (hT_pos s hs).ne'
    dsimp only [G, t1, t2, t3, t4, t5, t6, invTwoAdd]; rw [gaussTermDeriv_apply]
    simp only [gaussTerm_apply, shearAx', shearAx, id_eq]
    generalize Real.exp (-((v 0 - s) ^ 2 + (v 1) ^ 2) / (2 * (2 + s))) = E
    field_simp [hne, Real.pi_ne_zero]; ring
  have hs0 : s₀ ∈ ball s₀ ((2 + s₀) / 2) := mem_ball_self hr
  have hpt : ∀ v, HasDerivAt (fun s ↦ G s v) (D v) s₀ := fun v ↦
    (((((h1.1 s₀ hs0 v).add (h2.1 s₀ hs0 v)).add (h3.1 s₀ hs0 v)).add
      (h4.1 s₀ hs0 v)).add (h5.1 s₀ hs0 v)).add (h6.1 s₀ hs0 v) |>.congr_of_eventuallyEq
      (eventually_of_mem (ball_mem_nhds s₀ hr) fun s hs ↦ hG_eq s hs v)
  have hint : Integrable (fun v ↦ deriv (fun s ↦ G s v) s₀) := by
    rw [show (fun v ↦ deriv (fun s ↦ G s v) s₀) = D from funext fun v ↦ (hpt v).deriv]
    exact ((((h1.2.1.add h2.2.1).add h3.2.1).add h4.2.1).add h5.2.1).add h6.2.1
  have hint_eq : (fun s ↦ ∫ v, G s v) =ᶠ[𝓝 s₀] fun s ↦ (∫ v, t1 s v) + (∫ v, t2 s v) +
      (∫ v, t3 s v) + (∫ v, t4 s v) + (∫ v, t5 s v) + (∫ v, t6 s v) :=
    eventually_of_mem (ball_mem_nhds s₀ hr) fun s hs ↦ by
      have hi : ∀ C k a b, Integrable (invTwoAdd C k a b s) :=
        fun C k a b ↦ integrable_gaussTerm a b (hT_pos s hs)
      have i1 := hi (-(Real.pi)⁻¹) 3 p q; have i2 := hi (Real.pi)⁻¹ 4 p q
      have i3 := hi (-(4 * Real.pi)⁻¹) 2 p q; have i4 := hi (Real.pi)⁻¹ 4 (p + 1) q
      have i5 := hi (4 * Real.pi)⁻¹ 4 (p + 2) q; have i6 := hi (4 * Real.pi)⁻¹ 4 p (q + 2)
      dsimp only
      rw [integral_congr_ae (Eventually.of_forall fun v ↦ hG_eq s hs v),
        integral_add6 i1 i2 i3 i4 i5 i6]
  have hd_sum := (((((h1.2.2.add h2.2.2).add h3.2.2).add h4.2.2).add h5.2.2).add
    h6.2.2).congr_of_eventuallyEq hint_eq
  refine ⟨fun v ↦ (hpt v).differentiableAt, hint, hd_sum.congr_deriv ?_⟩
  symm
  rw [show (fun v ↦ deriv (fun s ↦ G s v) s₀) = D from funext fun v ↦ (hpt v).deriv,
    integral_add6 h1.2.1 h2.2.1 h3.2.1 h4.2.1 h5.2.1 h6.2.1]

private abbrev shearSf (μ₀ : ℝ) (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  w 1 * dxCoord 1 (fun z' ↦ shearF0 μ₀ z' w) 0 0 z.2.2

private abbrev shearSg (split : EnergySplit) (μ₀ : ℝ) (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  w 1 * dxCoord 1 (fun z' ↦ shearG0 split μ₀ z' w) 0 0 z.2.2

private lemma shearSf_coord1 (μ₀ : ℝ) (y v : EuclideanSpace ℝ (Fin 2)) :
    dxCoord 1 (fun z' ↦ shearF0 μ₀ z' v) 0 0 y =
      dxCoord 1 (fun z' ↦ shearF0 μ₀ z' v) 0 0 (WithLp.toLp 2 ![0, y 1]) := by
  rw [dxCoord_apply, dxCoord_apply, fderiv_eq_of_depends_on_coord1 (G := fun s ↦
    fEq 2 (2 + s)⁻¹ (WithLp.toLp 2 ![s, 0]) 1 (2 + s) v)
    (fun w ↦ by rcases shearCont_x_slice μ₀ w with ⟨hρ, hu, hT⟩; rw [shearF0_apply, hρ, hu, hT])
    y (WithLp.toLp 2 ![0, y 1]) (by simp)]

private lemma shearSg_coord1 (split : EnergySplit) (μ₀ : ℝ)
    (y v : EuclideanSpace ℝ (Fin 2)) :
    dxCoord 1 (fun z' ↦ shearG0 split μ₀ z' v) 0 0 y =
      dxCoord 1 (fun z' ↦ shearG0 split μ₀ z' v) 0 0 (WithLp.toLp 2 ![0, y 1]) := by
  rw [dxCoord_apply, dxCoord_apply, fderiv_eq_of_depends_on_coord1 (G := fun s ↦
    gEq split 2 (2 + s)⁻¹ (WithLp.toLp 2 ![s, 0]) 1 2 (2 + s) v)
    (fun w ↦ by rcases shearCont_x_slice μ₀ w with ⟨hρ, hu, hT⟩; rw [shearG0_apply, hρ, hu, hT])
    y (WithLp.toLp 2 ![0, y 1]) (by simp)]

private lemma shearSf_eq_gaussTermDeriv (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < 2 + y 1) (v : EuclideanSpace ℝ (Fin 2)) :
    shearSf μ₀ (0, 0, y) v =
      gaussTermDeriv shearAx id (fun r ↦ 2 + r) shearAx' (fun _ ↦ 1) (fun _ ↦ 1) 0 1 (y 1) v := by
  have hTx : HasDerivAt (fun r : ℝ ↦ 2 + r) 1 (y 1) :=
    ((hasDerivAt_const (y 1) (2 : ℝ)).add (hasDerivAt_id (y 1))).congr_deriv (by ring)
  have hderiv0 := hasDerivAt_gaussTerm (a := shearAx) (b := id) (T := fun r ↦ 2 + r)
    (a' := shearAx') (b' := fun _ ↦ 1) (T' := fun _ ↦ 1) 0 0 hy.ne'
    (hasDerivAt_shearAx hy.ne') (hasDerivAt_id (y 1)) hTx v
  have hdx := dxCoord_comp_coord1 (F := fun z ↦ shearF0 μ₀ z v) (t₁ := 0) (t₂ := 0) (x := y)
    (G := fun r ↦ gaussTerm shearAx id (fun s ↦ 2 + s) 0 0 r v)
    (fun y' ↦ by simpa only [pow_zero, one_mul] using shearAx_fEq_slice μ₀ 0 0 y' v) hderiv0 1
  simp only [ite_true] at hdx
  rw [shearSf, hdx, show v 1 = v 0 ^ 0 * v 1 ^ 1 by ring, mul_gaussTermDeriv, zero_add, zero_add]

private lemma shearSf_nhds_eq (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (fun r ↦ shearSf μ₀ (0, 0, WithLp.toLp 2 ![0, r]) v) =ᶠ[𝓝 (y 1)] fun r ↦
      gaussTermDeriv shearAx id (fun t ↦ 2 + t) shearAx' (fun _ ↦ 1) (fun _ ↦ 1) 0 1 r v :=
  eventually_of_mem (ball_mem_nhds (y 1) (half_pos hy)) fun r hr ↦ by
    dsimp only
    have h1 : (WithLp.toLp 2 ![0, r] : EuclideanSpace ℝ (Fin 2)) 1 = r := rfl
    rw [shearSf_eq_gaussTermDeriv μ₀ (y := WithLp.toLp 2 ![0, r])
      (two_add_pos_on_ball hy r hr) v, h1]

/-- `dxCoord 0` vanishes identically on the shear-flow `Sf` field. -/
theorem dxCoord_zero_shearSf (μ₀ t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    dxCoord 0 (fun z ↦ v 1 * dxCoord 1 (fun z' ↦
      fEq 2 (shearContRho z') (shearContU z') 1 (shearContT μ₀ z') v) 0 0 z.2.2) t₁ t₂ x = 0 :=
  dxCoord_zero_of_depends_on_coord1 (G := fun r ↦ shearSf μ₀ (0, 0, WithLp.toLp 2 ![0, r]) v)
    fun y ↦ congrArg (v 1 * ·) (shearSf_coord1 μ₀ y v)

/-- `dxCoord 0` vanishes identically on the shear-flow `Sg` field. -/
theorem dxCoord_zero_shearSg (split : EnergySplit) (μ₀ t₁ t₂ : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    dxCoord 0 (fun z ↦ v 1 * dxCoord 1 (fun z' ↦
      gEq split 2 (shearContRho z') (shearContU z') 1 2 (shearContT μ₀ z') v)
      0 0 z.2.2) t₁ t₂ x = 0 :=
  dxCoord_zero_of_depends_on_coord1 (G := fun r ↦ shearSg split μ₀ (0, 0, WithLp.toLp 2 ![0, r]) v)
    fun y ↦ congrArg (v 1 * ·) (shearSg_coord1 split μ₀ y v)

private lemma dxCoord_one_mul_shearSf_aux (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < 2 + y 1) (p q : ℕ) :
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearSf μ₀ z v) 0 0 y) ∧
    (∫ v, (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearSf μ₀ z v) 0 0 y =
      dxCoord 1 (fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ z v) 0 0 y) ∧
    DifferentiableAt ℝ (fun y' ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ (0, 0, y') v) y := by
  have hbase := shearAx_gaussDeriv hy p (1 + q)
  have hshift := shearAx_gaussDeriv hy 0 1
  have hpt : ∀ v, (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearSf μ₀ z v) 0 0 y =
      deriv (fun s ↦ gaussTermDeriv shearAx id (fun r ↦ 2 + r) shearAx'
        (fun _ ↦ 1) (fun _ ↦ 1) p (1 + q) s v) (y 1) := fun v ↦ by
    have hdx := dxCoord_comp_coord1 (F := fun z ↦ shearSf μ₀ z v) (t₁ := 0) (t₂ := 0) (x := y)
      (G := fun r ↦ shearSf μ₀ (0, 0, WithLp.toLp 2 ![0, r]) v)
      (fun y' ↦ congrArg (v 1 * ·) (shearSf_coord1 μ₀ y' v))
      ((hshift.1 v).hasDerivAt.congr_of_eventuallyEq (shearSf_nhds_eq μ₀ hy v)) 1
    simp only [ite_true] at hdx
    rw [hdx, ← ((hshift.1 v).hasDerivAt.const_mul ((v 0) ^ p * (v 1) ^ q)).deriv]
    congr 1; ext s; rw [mul_gaussTermDeriv, zero_add]
  have hev_int : (fun r ↦ ∫ v, (v 0) ^ p * (v 1) ^ q *
      shearSf μ₀ (0, 0, WithLp.toLp 2 ![0, r]) v) =ᶠ[𝓝 (y 1)]
      fun r ↦ ∫ v, gaussTermDeriv shearAx id (fun t ↦ 2 + t) shearAx' (fun _ ↦ 1) (fun _ ↦ 1)
        p (1 + q) r v :=
    eventually_of_mem (ball_mem_nhds (y 1) (half_pos hy)) fun r hr ↦
      integral_congr_ae (Eventually.of_forall fun v ↦ by
        dsimp only
        have h1 : (WithLp.toLp 2 ![0, r] : EuclideanSpace ℝ (Fin 2)) 1 = r := rfl
        rw [shearSf_eq_gaussTermDeriv μ₀ (y := WithLp.toLp 2 ![0, r])
          (two_add_pos_on_ball hy r hr) v, h1, mul_gaussTermDeriv, zero_add])
  have hderiv_r := hbase.2.2.congr_of_eventuallyEq hev_int
  have hsf_c : ∀ y', (∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ (0, 0, y') v) =
      ∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ (0, 0, WithLp.toLp 2 ![0, y' 1]) v := fun y' ↦
    integral_congr_ae (Eventually.of_forall fun v ↦
      congrArg ((v 0) ^ p * (v 1) ^ q * ·) (congrArg (v 1 * ·) (shearSf_coord1 μ₀ y' v)))
  refine ⟨hbase.2.1.congr (Eventually.of_forall fun v ↦ (hpt v).symm), ?_, ?_⟩
  · simp_rw [hpt]
    simpa only [ite_true] using
      (dxCoord_comp_coord1 (F := fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ z v)
        (t₁ := 0) (t₂ := 0) (x := y) hsf_c hderiv_r 1).symm
  · rw [show (fun y' ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ (0, 0, y') v) = fun y' ↦
        (fun r ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ (0, 0, WithLp.toLp 2 ![0, r]) v) (y' 1)
        from funext hsf_c]
    exact (hderiv_r.comp_hasFDerivAt y
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).differentiableAt

/-- `dxCoord 1` integrability and commutation for `(v 0)^p * (v 1)^q * Sf` at `(0, 0, y)`
for all `y` with `0 < 2 + y 1`. -/
theorem dxCoord_one_mul_shearSf (μ₀ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < 2 + y 1) (p q : ℕ) :
    let Sf : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z w ↦ w 1 * dxCoord 1
        (fun z' ↦ fEq 2 (shearContRho z') (shearContU z') 1 (shearContT μ₀ z') w)
        0 0 z.2.2
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ Sf z v) 0 0 y) ∧
    ∫ v, (v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ Sf z v) 0 0 y =
      dxCoord 1 (fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * Sf z v) 0 0 y :=
  ⟨(dxCoord_one_mul_shearSf_aux μ₀ hy p q).1, (dxCoord_one_mul_shearSf_aux μ₀ hy p q).2.1⟩

private lemma shearEnergy_slice_pt (split : EnergySplit) (μ₀ : ℝ)
    {y' : EuclideanSpace ℝ (Fin 2)} (hy' : 0 < 2 + y' 1) (v : EuclideanSpace ℝ (Fin 2)) :
    energyIntegrand split (shearSf μ₀ (0, 0, y')) (shearSg split μ₀ (0, 0, y')) v =
      shearContT μ₀ (0, 0, y') * shearSf μ₀ (0, 0, y') v + v 1 * shearF0 μ₀ (0, 0, y') v +
      (1 / 2 : ℝ) * (v 0) ^ 2 * shearSf μ₀ (0, 0, y') v +
      (1 / 2 : ℝ) * (v 1) ^ 2 * shearSf μ₀ (0, 0, y') v := by
  have he_v1 : energyIntegrand split (shearSf μ₀ (0, 0, y')) (shearSg split μ₀ (0, 0, y')) v =
      v 1 * energyIntegrand split (fun w ↦ dxCoord 1 (fun z ↦ shearF0 μ₀ z w) 0 0 y')
        (fun w ↦ dxCoord 1 (fun z ↦ shearG0 split μ₀ z w) 0 0 y') v := by
    cases split
    · simp only [shearSg, energyIntegrand_totalEnergy]
    · simp only [shearSf, shearSg, energyIntegrand_internalNonTranslational]; ring
  rw [he_v1, energyIntegrand_dxCoord1_shearCont_pt split μ₀ hy' v,
    (shearCont_x_slice μ₀ y').2.2]
  simp only [shearSf]; ring

private lemma integral_shearEnergy_slice (split : EnergySplit) (μ₀ : ℝ)
    {y' : EuclideanSpace ℝ (Fin 2)} (hy' : 0 < 2 + y' 1) (p q : ℕ) :
    ∫ v, (v 0) ^ p * (v 1) ^ q *
        energyIntegrand split (shearSf μ₀ (0, 0, y')) (shearSg split μ₀ (0, 0, y')) v =
      shearContT μ₀ (0, 0, y') * (∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ (0, 0, y') v) +
      (∫ v, (v 0) ^ p * (v 1) ^ (q + 1) * shearF0 μ₀ (0, 0, y') v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ (p + 2) * (v 1) ^ q * shearSf μ₀ (0, 0, y') v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ p * (v 1) ^ (q + 2) * shearSf μ₀ (0, 0, y') v) := by
  have is_sf : ∀ a b : ℕ, Integrable (fun v ↦ (v 0) ^ a * (v 1) ^ b * shearSf μ₀ (0, 0, y') v) :=
    fun a b ↦ by
      simpa only [shearSf, pow_add, pow_one, mul_assoc] using
        (dxCoord_one_mul_fEq_shearCont μ₀ hy' a (b + 1)).1
  have is0 := (is_sf p q).const_mul (shearContT μ₀ (0, 0, y'))
  have is2 := (is_sf (p + 2) q).const_mul (1 / 2 : ℝ)
  have is3 := (is_sf p (q + 2)).const_mul (1 / 2 : ℝ)
  have if1 := integrable_shearF0 μ₀ (by rw [(shearCont_x_slice μ₀ y').2.2]; exact hy') p (q + 1)
  rw [show (fun v ↦ (v 0) ^ p * (v 1) ^ q * energyIntegrand split (shearSf μ₀ (0, 0, y'))
      (shearSg split μ₀ (0, 0, y')) v) = fun v ↦
      shearContT μ₀ (0, 0, y') * ((v 0) ^ p * (v 1) ^ q * shearSf μ₀ (0, 0, y') v) +
      ((v 0) ^ p * (v 1) ^ (q + 1) * shearF0 μ₀ (0, 0, y') v) +
      (1 / 2 : ℝ) * ((v 0) ^ (p + 2) * (v 1) ^ q * shearSf μ₀ (0, 0, y') v) +
      (1 / 2 : ℝ) * ((v 0) ^ p * (v 1) ^ (q + 2) * shearSf μ₀ (0, 0, y') v) from
    funext fun v ↦ by rw [shearEnergy_slice_pt split μ₀ hy' v, pow_add, pow_add, pow_add, pow_one]
                      ring]
  rw [integral_add4 is0 if1 is2 is3, integral_const_mul, integral_const_mul, integral_const_mul]

/-- `dxCoord 1` integrability and commutation for `(v 0)^p * (v 1)^q * energyIntegrand split Sf Sg`
at `(0, 0, y)` for all `y` with `0 < 2 + y 1`. -/
theorem dxCoord_one_mul_shearEnergy1 (split : EnergySplit) (μ₀ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1) (p q : ℕ) :
    let Sf : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z w ↦ w 1 * dxCoord 1
        (fun z' ↦ fEq 2 (shearContRho z') (shearContU z') 1 (shearContT μ₀ z') w)
        0 0 z.2.2
    let Sg : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z w ↦ w 1 * dxCoord 1
        (fun z' ↦ gEq split 2 (shearContRho z') (shearContU z') 1 2 (shearContT μ₀ z') w)
        0 0 z.2.2
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q * energyIntegrand split
      (fun w ↦ dxCoord 1 (fun z ↦ Sf z w) 0 0 y)
      (fun w ↦ dxCoord 1 (fun z ↦ Sg z w) 0 0 y) v) ∧
    ∫ v, (v 0) ^ p * (v 1) ^ q * energyIntegrand split
      (fun w ↦ dxCoord 1 (fun z ↦ Sf z w) 0 0 y)
      (fun w ↦ dxCoord 1 (fun z ↦ Sg z w) 0 0 y) v =
      dxCoord 1 (fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q *
        energyIntegrand split (Sf z) (Sg z) v) 0 0 y := by
  dsimp only
  have hSf_base := shearAx_gaussDeriv hy 0 1
  have hsf_pq := dxCoord_one_mul_shearSf_aux μ₀ hy p q
  have hsf_p2q := dxCoord_one_mul_shearSf_aux μ₀ hy (p + 2) q
  have hsf_pq2 := dxCoord_one_mul_shearSf_aux μ₀ hy p (q + 2)
  have hf_pq1 := dxCoord_one_mul_fEq_shearCont_aux μ₀ hy p (q + 1)
  have hT_diff := shearCont_T_diff_x μ₀ y
  have hT_dx := dxCoord_one_shearCont_T μ₀ y
  have hT_val : shearContT μ₀ (0, 0, y) = 2 + y 1 := (shearCont_x_slice μ₀ y).2.2
  have hpt : ∀ v, (v 0) ^ p * (v 1) ^ q * energyIntegrand split
      (fun w ↦ dxCoord 1 (fun z ↦ shearSf μ₀ z w) 0 0 y)
      (fun w ↦ dxCoord 1 (fun z ↦ shearSg split μ₀ z w) 0 0 y) v =
      (2 + y 1) * ((v 0) ^ p * (v 1) ^ q * dxCoord 1 (fun z ↦ shearSf μ₀ z v) 0 0 y) +
      2 * ((v 0) ^ p * (v 1) ^ (q + 1) * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y) +
      (1 / 2 : ℝ) * ((v 0) ^ (p + 2) * (v 1) ^ q * dxCoord 1 (fun z ↦ shearSf μ₀ z v) 0 0 y) +
      (1 / 2 : ℝ) * ((v 0) ^ p * (v 1) ^ (q + 2) * dxCoord 1 (fun z ↦ shearSf μ₀ z v) 0 0 y) :=
    fun v ↦ by
      have hf_d := shearCont_fEq_diff_x μ₀ hy v
      have dSf : DifferentiableAt ℝ (fun y' ↦ shearSf μ₀ (0, 0, y') v) y := by
        rw [show (fun y' ↦ shearSf μ₀ (0, 0, y') v) =
            fun y' ↦ shearSf μ₀ (0, 0, WithLp.toLp 2 ![0, y' 1]) v from
          funext fun y' ↦ congrArg (v 1 * ·) (shearSf_coord1 μ₀ y' v)]
        exact (((hSf_base.1 v).hasDerivAt.congr_of_eventuallyEq
          (shearSf_nhds_eq μ₀ hy v)).comp_hasFDerivAt y
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).differentiableAt
      have hev_E : (fun y' ↦ energyIntegrand split (shearSf μ₀ (0, 0, y'))
          (shearSg split μ₀ (0, 0, y')) v) =ᶠ[𝓝 y] fun y' ↦
          shearContT μ₀ (0, 0, y') * shearSf μ₀ (0, 0, y') v + v 1 * shearF0 μ₀ (0, 0, y') v +
          (1 / 2 : ℝ) * (v 0) ^ 2 * shearSf μ₀ (0, 0, y') v +
          (1 / 2 : ℝ) * (v 1) ^ 2 * shearSf μ₀ (0, 0, y') v :=
        eventually_of_mem (ball_mem_nhds y (half_pos hy)) fun y' hy' ↦
          shearEnergy_slice_pt split μ₀ (two_add_pos_on_space_ball hy hy') v
      have d1 := hT_diff.mul dSf; have d2 := hf_d.const_mul (v 1)
      have d3 := dSf.const_mul ((1 / 2 : ℝ) * (v 0) ^ 2)
      have d4 := dSf.const_mul ((1 / 2 : ℝ) * (v 1) ^ 2)
      have hEd := (((d1.add d2).add d3).add d4).congr_of_eventuallyEq hev_E
      have hSg_diff : DifferentiableAt ℝ (fun y' ↦ shearSg split μ₀ (0, 0, y') v) y := by
        cases split
        · rw [show (fun y' ↦ shearSg .totalEnergy μ₀ (0, 0, y') v) =
              fun y' ↦ energyIntegrand .totalEnergy (shearSf μ₀ (0, 0, y'))
                (shearSg .totalEnergy μ₀ (0, 0, y')) v from
            funext fun y' ↦ (energyIntegrand_totalEnergy _ _ v).symm]
          exact hEd
        · rw [show (fun y' ↦ shearSg .internalNonTranslational μ₀ (0, 0, y') v) =
              fun y' ↦ energyIntegrand .internalNonTranslational (shearSf μ₀ (0, 0, y'))
                (shearSg .internalNonTranslational μ₀ (0, 0, y')) v -
                ((1 / 2 : ℝ) * ‖v‖ ^ 2) * shearSf μ₀ (0, 0, y') v from
            funext fun y' ↦ by rw [energyIntegrand_internalNonTranslational]; ring]
          exact hEd.sub (dSf.const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2))
      rw [dxCoord_one_energyIntegrand_eq split (f := shearSf μ₀) (g := shearSg split μ₀) v
          dSf hSg_diff,
        dxCoord_congr_nhds 1 (F := fun z ↦ energyIntegrand split (shearSf μ₀ z)
          (shearSg split μ₀ z) v)
          (G := fun z ↦ shearContT μ₀ z * shearSf μ₀ z v + v 1 * shearF0 μ₀ z v +
            (1 / 2 : ℝ) * (v 0) ^ 2 * shearSf μ₀ z v +
            (1 / 2 : ℝ) * (v 1) ^ 2 * shearSf μ₀ z v) hev_E,
        dxCoord_add 1 ((d1.add d2).add d3) d4, dxCoord_add 1 (d1.add d2) d3,
        dxCoord_add 1 d1 d2, dxCoord_mul 1 hT_diff dSf,
        dxCoord_const_mul 1 (v 1) (F := fun z ↦ shearF0 μ₀ z v) hf_d,
        dxCoord_const_mul 1 ((1 / 2 : ℝ) * (v 0) ^ 2) (F := fun z ↦ shearSf μ₀ z v) dSf,
        dxCoord_const_mul 1 ((1 / 2 : ℝ) * (v 1) ^ 2) (F := fun z ↦ shearSf μ₀ z v) dSf,
        hT_dx, hT_val,
        show shearSf μ₀ (0, 0, y) v = v 1 * dxCoord 1 (fun z' ↦ shearF0 μ₀ z' v) 0 0 y from rfl,
        pow_add, pow_add, pow_add, pow_one]
      ring
  have i1 := hsf_pq.1.const_mul (2 + y 1); have i2 := hf_pq1.1.const_mul 2
  have i3 := hsf_p2q.1.const_mul (1 / 2 : ℝ); have i4 := hsf_pq2.1.const_mul (1 / 2 : ℝ)
  refine ⟨(((i1.add i2).add i3).add i4).congr (Eventually.of_forall fun v ↦ (hpt v).symm), ?_⟩
  simp_rw [hpt]
  rw [integral_add4 i1 i2 i3 i4, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hsf_pq.2.1, hsf_p2q.2.1, hsf_pq2.2.1]
  have hrhs := dxCoord_congr_nhds 1 (t₁ := 0) (t₂ := 0) (x := y)
    (F := fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q *
      energyIntegrand split (shearSf μ₀ z) (shearSg split μ₀ z) v)
    (G := fun z ↦ shearContT μ₀ z * (∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ z v) +
      (∫ v, (v 0) ^ p * (v 1) ^ (q + 1) * shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ (p + 2) * (v 1) ^ q * shearSf μ₀ z v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ p * (v 1) ^ (q + 2) * shearSf μ₀ z v))
    (eventually_of_mem (ball_mem_nhds y (half_pos hy)) fun y' hy' ↦
      integral_shearEnergy_slice split μ₀ (two_add_pos_on_space_ball hy hy') p q)
  have d1 := hT_diff.mul hsf_pq.2.2; have d2 := hf_pq1.2.2
  have d3 := hsf_p2q.2.2.const_mul (1 / 2 : ℝ); have d4 := hsf_pq2.2.2.const_mul (1 / 2 : ℝ)
  rw [hrhs, dxCoord_add 1 ((d1.add d2).add d3) d4, dxCoord_add 1 (d1.add d2) d3,
    dxCoord_add 1 d1 d2, dxCoord_mul 1 hT_diff hsf_pq.2.2,
    dxCoord_const_mul 1 (1 / 2 : ℝ) hsf_p2q.2.2,
    dxCoord_const_mul 1 (1 / 2 : ℝ) hsf_pq2.2.2, hT_dx, hT_val, ← hf_pq1.2.1]
  rw [show (∫ v, (v 0) ^ p * (v 1) ^ q * shearSf μ₀ (0, 0, y) v) =
      ∫ v, (v 0) ^ p * (v 1) ^ (q + 1) * dxCoord 1 (fun z ↦ shearF0 μ₀ z v) 0 0 y from
    integral_congr_ae (Eventually.of_forall fun v ↦ by
      simp only [shearSf, pow_add, pow_one]; ring)]
  ring

end Papers.arxiv_2510_04197
