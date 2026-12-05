module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13695.CompleteMonotonicity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Example 2 Sufficiency: Hadamard Coordinates and Riesz Laplace Integral on `(0, ∞)⁴`

Formalizes the Hadamard Lorentz coordinates, the 3D Householder reflection, the Riesz Laplace
integral on the forward Lorentz cone, and the sufficiency direction of Example 2 (Scott–Sokal,
Cor. 1.6, p. 329) of Constantin P. Niculescu, *Old and New on Strongly Subadditive/Superadditive
Functions* (`arXiv:2501.13695`), under standard Lean axioms:

- `elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_of_zero_or_ge_one`: for `β = 0 ∨ 1 ≤ β`,
  `x ↦ elemSymmTwo4 x ^ (-β)` is completely monotone on `piPosCone 4 = (0, ∞)⁴`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13695

open Filter Set Topology MeasureTheory
open scoped ContDiff NNReal ENNReal MeasureTheory

/-! ### 1. Hadamard Coordinates and Lorentz Quadratic Form -/

section HadamardLorentz

private def hadamardU0 (x : Fin 4 → ℝ) : ℝ := (x 0 + x 1 + x 2 + x 3) / 2
private def hadamardU1 (x : Fin 4 → ℝ) : ℝ := (x 0 + x 1 - x 2 - x 3) / 2
private def hadamardU2 (x : Fin 4 → ℝ) : ℝ := (x 0 - x 1 + x 2 - x 3) / 2
private def hadamardU3 (x : Fin 4 → ℝ) : ℝ := (x 0 - x 1 - x 2 + x 3) / 2

/-- Time-like Lorentz coordinate `√3 * (x₀ + x₁ + x₂ + x₃) / 2` in the Hadamard diagonalization of
`2 * elemSymmTwo4`. -/
def lorentzT (x : Fin 4 → ℝ) : ℝ := Real.sqrt 3 * hadamardU0 x

/-- Coordinate formula for `lorentzT`. -/
theorem lorentzT_def (x : Fin 4 → ℝ) :
    lorentzT x = Real.sqrt 3 * ((x 0 + x 1 + x 2 + x 3) / 2) := by
  simp only [lorentzT, hadamardU0]

/-- Space-like Lorentz coordinates `(u₁, u₂, u₃)` in the Hadamard diagonalization of
`2 * elemSymmTwo4`. -/
def lorentzV (x : Fin 4 → ℝ) : Fin 3 → ℝ
  | 0 => hadamardU1 x
  | 1 => hadamardU2 x
  | 2 => hadamardU3 x

/-- Zeroth space-like Lorentz coordinate `lorentzV x 0`. -/
theorem lorentzV_zero (x : Fin 4 → ℝ) :
    lorentzV x 0 = (x 0 + x 1 - x 2 - x 3) / 2 := by
  simp only [lorentzV, hadamardU1]

/-- First space-like Lorentz coordinate `lorentzV x 1`. -/
theorem lorentzV_one (x : Fin 4 → ℝ) :
    lorentzV x 1 = (x 0 - x 1 + x 2 - x 3) / 2 := by
  simp only [lorentzV, hadamardU2]

/-- Second space-like Lorentz coordinate `lorentzV x 2`. -/
theorem lorentzV_two (x : Fin 4 → ℝ) :
    lorentzV x 2 = (x 0 - x 1 - x 2 + x 3) / 2 := by
  simp only [lorentzV, hadamardU3]

/-- Hadamard Lorentz quadratic form identity `t(x)² - ‖v(x)‖² = 2 * e₂(x)`. -/
theorem lorentzT_sq_sub_lorentzV_sq_eq (x : Fin 4 → ℝ) :
    lorentzT x ^ 2 - ∑ i : Fin 3, (lorentzV x i) ^ 2 = 2 * elemSymmTwo4 x := by
  simp only [lorentzT, lorentzV, hadamardU0, hadamardU1, hadamardU2, hadamardU3, elemSymmTwo4_def,
    Fin.sum_univ_three]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

/-- Positivity of `elemSymmTwo4` on the open positive orthant `piPosCone 4`. -/
theorem elemSymmTwo4_pos_of_mem_piPosCone {x : Fin 4 → ℝ}
    (hx : x ∈ (piPosCone 4 : Set (Fin 4 → ℝ))) : 0 < elemSymmTwo4 x := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  rw [elemSymmTwo4_def]; nlinarith

private lemma contDiff_elemSymmTwo4 : ContDiff ℝ ∞ elemSymmTwo4 := by
  have h : elemSymmTwo4 = fun x : Fin 4 → ℝ ↦
      x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 :=
    funext elemSymmTwo4_def
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff
  rw [h]
  exact ((((((hp 0).mul (hp 1)).add ((hp 0).mul (hp 2))).add ((hp 0).mul (hp 3))).add
    ((hp 1).mul (hp 2))).add ((hp 1).mul (hp 3))).add ((hp 2).mul (hp 3))

private lemma lorentzT_pos_of_mem_piPosCone {x : Fin 4 → ℝ}
    (hx : x ∈ (piPosCone 4 : Set (Fin 4 → ℝ))) : 0 < lorentzT x := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  unfold lorentzT hadamardU0
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

private lemma lorentzV_sq_lt_lorentzT_sq {x : Fin 4 → ℝ}
    (hx : x ∈ (piPosCone 4 : Set (Fin 4 → ℝ))) :
    ∑ i : Fin 3, (lorentzV x i) ^ 2 < lorentzT x ^ 2 := by
  linarith [elemSymmTwo4_pos_of_mem_piPosCone hx, lorentzT_sq_sub_lorentzV_sq_eq x]

private def lorentzDualCLM (p₀ : ℝ) (p : Fin 3 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ p₀ * lorentzT x + ∑ i : Fin 3, p i * lorentzV x i
      map_add' := fun x y ↦ by
        simp only [lorentzT, lorentzV, hadamardU0, hadamardU1, hadamardU2, hadamardU3,
          Fin.sum_univ_three, Pi.add_apply]; ring
      map_smul' := fun c x ↦ by
        simp only [lorentzT, lorentzV, hadamardU0, hadamardU1, hadamardU2, hadamardU3,
          Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma lorentzDualCLM_apply (p₀ : ℝ) (p : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    lorentzDualCLM p₀ p x = p₀ * lorentzT x + ∑ i : Fin 3, p i * lorentzV x i := rfl

private lemma continuous_lorentzDualCLM :
    Continuous (fun q : ℝ × (Fin 3 → ℝ) ↦ lorentzDualCLM q.1 q.2) := by
  let proj : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ lorentzDualCLM q.1 q.2) = fun q ↦
      ((q.1 * Real.sqrt 3 + q.2 0 + q.2 1 + q.2 2) / 2) • proj 0 +
      ((q.1 * Real.sqrt 3 + q.2 0 - q.2 1 - q.2 2) / 2) • proj 1 +
      ((q.1 * Real.sqrt 3 - q.2 0 + q.2 1 - q.2 2) / 2) • proj 2 +
      ((q.1 * Real.sqrt 3 - q.2 0 - q.2 1 + q.2 2) / 2) • proj 3 := by
    ext q x
    simp only [lorentzDualCLM_apply, lorentzT, lorentzV, hadamardU0, hadamardU1, hadamardU2,
      hadamardU3, Fin.sum_univ_three, add_apply, smul_apply, proj,
      ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have h0 : Continuous (fun q : ℝ × (Fin 3 → ℝ) ↦ q.1 * Real.sqrt 3) :=
    continuous_fst.mul continuous_const
  have hp : ∀ i : Fin 3, Continuous (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 i) := fun i ↦
    (continuous_apply i).comp continuous_snd
  rw [hfun]
  exact (((((((h0.add (hp 0)).add (hp 1)).add (hp 2)).div_const 2).smul continuous_const).add
    (((((h0.add (hp 0)).sub (hp 1)).sub (hp 2)).div_const 2).smul continuous_const)).add
    (((((h0.sub (hp 0)).add (hp 1)).sub (hp 2)).div_const 2).smul continuous_const)).add
    (((((h0.sub (hp 0)).sub (hp 1)).add (hp 2)).div_const 2).smul continuous_const)

private lemma lorentzDualCLM_mem_dualCone {p₀ : ℝ} {p : Fin 3 → ℝ}
    (hp₀ : 0 ≤ p₀) (hp : ∑ i : Fin 3, (p i) ^ 2 ≤ p₀ ^ 2) :
    lorentzDualCLM p₀ p ∈ dualCone (piPosCone 4) := by
  intro x hx
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ p₀ ^ 2 := by simpa [Fin.sum_univ_three] using hp
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsp : 0 ≤ p₀ * Real.sqrt 3 := mul_nonneg hp₀ (Real.sqrt_nonneg 3)
  have hcs : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≤ p₀ ^ 2 → 0 ≤ p₀ * Real.sqrt 3 + a + b + c := by
    intro a b c habc
    have h1 : (a + b + c) ^ 2 ≤ (p₀ * Real.sqrt 3) ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), hs3]
    nlinarith
  have hc0 := hcs (p 0) (p 1) (p 2) hsq
  have hc1 : 0 ≤ p₀ * Real.sqrt 3 + p 0 - p 1 - p 2 := by
    linarith [hcs (p 0) (-p 1) (-p 2) (by linarith)]
  have hc2 : 0 ≤ p₀ * Real.sqrt 3 - p 0 + p 1 - p 2 := by
    linarith [hcs (-p 0) (p 1) (-p 2) (by linarith)]
  have hc3 : 0 ≤ p₀ * Real.sqrt 3 - p 0 - p 1 + p 2 := by
    linarith [hcs (-p 0) (-p 1) (p 2) (by linarith)]
  have hval : lorentzDualCLM p₀ p x =
      ((p₀ * Real.sqrt 3 + p 0 + p 1 + p 2) / 2) * x 0 +
      ((p₀ * Real.sqrt 3 + p 0 - p 1 - p 2) / 2) * x 1 +
      ((p₀ * Real.sqrt 3 - p 0 + p 1 - p 2) / 2) * x 2 +
      ((p₀ * Real.sqrt 3 - p 0 - p 1 + p 2) / 2) * x 3 := by
    simp only [lorentzDualCLM_apply, lorentzT, lorentzV, hadamardU0, hadamardU1, hadamardU2,
      hadamardU3, Fin.sum_univ_three]; ring
  rw [hval]
  nlinarith [(hx 0).le, (hx 1).le, (hx 2).le, (hx 3).le]

end HadamardLorentz

/-! ### 2. 3D Householder Reflection and Riesz Laplace Integral (`β > 1`) -/

section RieszIntegral

private def vec3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

private def householderVec (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  v - vec3 0 0 (Real.sqrt (∑ i : Fin 3, (v i) ^ 2))

private def householderLM (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := p - (2 * (∑ i : Fin 3, p i * w i) / (∑ i : Fin 3, (w i) ^ 2)) • w
  map_add' p q := by
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  map_smul' c p := by
    ext j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply, Fin.sum_univ_three]; ring

private lemma householderLM_involutive {w : Fin 3 → ℝ} (hw : ∑ i : Fin 3, (w i) ^ 2 ≠ 0)
    (p : Fin 3 → ℝ) : householderLM w (householderLM w p) = p := by
  ext j
  simp only [householderLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three] at hw ⊢
  field_simp [hw]; ring

private lemma householderLM_sum_sq {w : Fin 3 → ℝ} (hw : ∑ i : Fin 3, (w i) ^ 2 ≠ 0)
    (p : Fin 3 → ℝ) : ∑ i : Fin 3, (householderLM w p i) ^ 2 = ∑ i : Fin 3, (p i) ^ 2 := by
  simp only [householderLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three] at hw ⊢
  field_simp [hw]; ring

private def householderEquiv (v : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  if hw : ∑ i : Fin 3, (householderVec v i) ^ 2 = 0 then LinearEquiv.refl ℝ (Fin 3 → ℝ)
  else
    { toLinearMap := householderLM (householderVec v)
      invFun := householderLM (householderVec v)
      left_inv := householderLM_involutive hw
      right_inv := householderLM_involutive hw }

private lemma householderEquiv_involutive (v p : Fin 3 → ℝ) :
    householderEquiv v (householderEquiv v p) = p := by
  unfold householderEquiv; split_ifs with hw
  · rfl
  · exact householderLM_involutive hw p

private lemma householderEquiv_sum_sq (v p : Fin 3 → ℝ) :
    ∑ i : Fin 3, (householderEquiv v p i) ^ 2 = ∑ i : Fin 3, (p i) ^ 2 := by
  unfold householderEquiv; split_ifs with hw
  · rfl
  · exact householderLM_sum_sq hw p

private lemma householderEquiv_dot_v (v p : Fin 3 → ℝ) :
    ∑ i : Fin 3, v i * householderEquiv v p i = Real.sqrt (∑ i : Fin 3, (v i) ^ 2) * p 2 := by
  set r := Real.sqrt (∑ i : Fin 3, (v i) ^ 2)
  have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_three]
  have hr_def : Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = r := by simp [r, Fin.sum_univ_three]
  unfold householderEquiv; split_ifs with hw
  · have hw' : v 0 ^ 2 + v 1 ^ 2 + (v 2 - r) ^ 2 = 0 := by
      simpa [householderVec, vec3, Fin.sum_univ_three, hr_def] using hw
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 - r)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 - r)]
    have hv2 : v 2 = r := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 - r)]
    simp [Fin.sum_univ_three, hv0, hv1, hv2]
  · simp only [LinearEquiv.coe_mk, householderLM, LinearMap.coe_mk, AddHom.coe_mk,
      householderVec, vec3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      hr_def, sub_zero] at hw ⊢
    set d : ℝ := v 0 ^ 2 + v 1 ^ 2 + (v 2 - r) ^ 2
    have hvw : v 0 * v 0 + v 1 * v 1 + v 2 * (v 2 - r) = d / 2 := by dsimp [d]; linarith [hr_sq]
    set dot : ℝ := p 0 * v 0 + p 1 * v 1 + p 2 * (v 2 - r)
    calc v 0 * (p 0 - 2 * dot / d * v 0) + v 1 * (p 1 - 2 * dot / d * v 1) +
          v 2 * (p 2 - 2 * dot / d * (v 2 - r))
        = (v 0 * p 0 + v 1 * p 1 + v 2 * p 2) -
            (2 * dot / d) * (v 0 * v 0 + v 1 * v 1 + v 2 * (v 2 - r)) := by ring
      _ = (v 0 * p 0 + v 1 * p 1 + v 2 * p 2) - (2 * dot / d) * (d / 2) := by rw [hvw]
      _ = (v 0 * p 0 + v 1 * p 1 + v 2 * p 2) - dot := by
            rw [show (2 * dot / d) * (d / 2) = dot by field_simp [hw]]
      _ = r * p 2 := by dsimp [dot]; ring

private lemma householderEquiv_measurePreserving (v : Fin 3 → ℝ) :
    MeasurePreserving (householderEquiv v) volume volume := by
  let H := householderEquiv v
  have hcomp : (H : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).comp (H : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      LinearMap.id := LinearMap.ext fun p ↦ householderEquiv_involutive v p
  have hdet_sq : LinearMap.det (H : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs_det : |LinearMap.det (H.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| = 1 := by
    have hsymm : (H.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
        (H : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :=
      LinearMap.ext fun p ↦ (H.symm_apply_eq).mpr (householderEquiv_involutive v p).symm
    rw [hsymm]
    nlinarith [sq_abs (LinearMap.det (H : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))),
      abs_nonneg (LinearMap.det (H : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))]
  have hmeas : Measurable (householderEquiv v) := H.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearEquiv volume H s, habs_det,
    ENNReal.ofReal_one, one_mul]

private def lorentzCone4 : Set (ℝ × (Fin 3 → ℝ)) :=
  {q | 0 < q.1 ∧ ∑ i : Fin 3, (q.2 i) ^ 2 < q.1 ^ 2}

private lemma continuous_sum_sq3 :
    Continuous (fun q : ℝ × (Fin 3 → ℝ) ↦ ∑ i : Fin 3, (q.2 i) ^ 2) := by
  simp only [Fin.sum_univ_three]
  exact ((((continuous_apply (0 : Fin 3)).comp continuous_snd).pow 2).add
    (((continuous_apply (1 : Fin 3)).comp continuous_snd).pow 2)).add
    (((continuous_apply (2 : Fin 3)).comp continuous_snd).pow 2)

private lemma measurableSet_lorentzCone4 : MeasurableSet lorentzCone4 := by
  have hfst : Continuous (Prod.fst : ℝ × (Fin 3 → ℝ) → ℝ) := continuous_fst
  exact ((isOpen_lt continuous_const hfst).inter
    (isOpen_lt continuous_sum_sq3 (hfst.pow 2))).measurableSet

private def rieszConst (β : ℝ) : ℝ :=
  Real.pi * (2 : ℝ) ^ (2 * β - 1) * Real.Gamma (β - 1) * Real.Gamma β

private lemma rieszConst_pos {β : ℝ} (hβ : 1 < β) : 0 < rieszConst β := by
  unfold rieszConst
  have hg1 : 0 < Real.Gamma (β - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma β := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma lintegral_comp_two_mul (f : ℝ → ℝ≥0∞) :
    ∫⁻ z : ℝ, f (2 * z) = ENNReal.ofReal (1 / 2) * ∫⁻ a : ℝ, f a := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2 : ℝ) (by norm_num)
  have hmeas : Measurable (fun z : ℝ ↦ (2 : ℝ) * z) := e.continuous.measurable
  have hmp : MeasurePreserving (fun z : ℝ ↦ (2 : ℝ) * z) volume
      (ENNReal.ofReal (1 / 2) • (volume : Measure ℝ)) := by
    refine ⟨hmeas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs, smul_apply, smul_eq_mul,
      show (fun z : ℝ ↦ (2 : ℝ) * z) = fun z : ℝ ↦ (2 : ℝ) • z from rfl,
      Measure.addHaar_preimage_smul (volume : Measure ℝ) (r := (2 : ℝ)) (by norm_num) s]
    simp [Module.finrank_self, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), one_div]
  rw [hmp.lintegral_comp_emb e.measurableEmbedding, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_fin3_eq_iterated {f : (Fin 3 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : Fin 3 → ℝ, f p = ∫⁻ z : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ y₂ : ℝ, f (vec3 y₁ y₂ z) := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  let e3 := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    e1.trans ((MeasurableEquiv.refl ℝ).prodCongr (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3)))
  have hmp : MeasurePreserving e volume volume :=
    ((MeasurePreserving.id volume).prod
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
        ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ)))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)
  have he_symm : ∀ (z y₁ y₂ : ℝ), e.symm (z, (y₁, y₂)) = vec3 y₁ y₂ z := fun z y₁ y₂ ↦
    e.injective (by rw [e.apply_symm_apply]; rfl)
  have h1 : ∫⁻ p : Fin 3 → ℝ, f p = ∫⁻ q : ℝ × (ℝ × ℝ), f (e.symm q) := by
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding (fun q ↦ f (e.symm q))]
    congr 1; ext p; simp
  have hmeas_symm : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ f (e.symm q)) := hf.comp e.symm.measurable
  rw [h1]
  change ∫⁻ q : ℝ × (ℝ × ℝ), f (e.symm q) ∂(volume.prod volume) = _
  rw [lintegral_prod _ hmeas_symm.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  have hmeas_z : Measurable (fun w : ℝ × ℝ ↦ f (e.symm (z, w))) :=
    hmeas_symm.comp (measurable_const.prodMk measurable_id)
  change ∫⁻ w : ℝ × ℝ, f (e.symm (z, w)) ∂(volume.prod volume) = _
  rw [lintegral_prod _ hmeas_z.aemeasurable]
  exact lintegral_congr fun y₁ ↦ lintegral_congr fun y₂ ↦ by rw [he_symm]

private lemma lintegral_gaussian_ofReal {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-c * x ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / c)) := by
  rw [← integral_gaussian c, ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul_sq hc) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]

private lemma lintegral_gamma_ofReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) volume := by
    have h1 : Integrable ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-t) * t ^ (a - 1)))
        volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent ha)
    have h2 := (h1.comp_mul_left' hr.ne').const_mul (r ^ (-(a - 1)))
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h2.congr (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp only [Set.indicator_of_mem (mem_Ioi.mpr (mul_pos hr ht)),
        Set.indicator_of_mem (mem_Ioi.mpr ht)]
      rw [Real.mul_rpow hr.le ht.le, show r ^ (-(a - 1)) * (Real.exp (-(r * t)) *
        (r ^ (a - 1) * t ^ (a - 1))) = (r ^ (-(a - 1)) * r ^ (a - 1)) *
        (t ^ (a - 1) * Real.exp (-(r * t))) by ring, ← Real.rpow_add hr, neg_add_cancel,
        Real.rpow_zero, one_mul]
    · have hrt : ¬ 0 < r * t := fun h ↦ ht (pos_of_mul_pos_right h hr.le)
      simp [Set.indicator_of_notMem, mem_Ioi, ht, hrt]
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le

private lemma lintegral_plane_rot_half {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p₀ : ℝ, ∫⁻ z : ℝ, f (p₀, z) =
      ENNReal.ofReal (1 / 2) * ∫⁻ a : ℝ, ∫⁻ b : ℝ, f ((a + b) / 2, (a - b) / 2) := by
  have h1 : ∫⁻ p₀ : ℝ, ∫⁻ z : ℝ, f (p₀, z) = ∫⁻ z : ℝ, ∫⁻ p₀ : ℝ, f (p₀, z) :=
    lintegral_lintegral_swap hf.aemeasurable
  have h2 : ∫⁻ z : ℝ, ∫⁻ p₀ : ℝ, f (p₀, z) = ∫⁻ z : ℝ, ∫⁻ b : ℝ, f (b + z, z) :=
    lintegral_congr fun z ↦ (lintegral_add_right_eq_self (fun p₀ ↦ f (p₀, z)) z).symm
  have h3 : ∫⁻ z : ℝ, ∫⁻ b : ℝ, f (b + z, z) = ∫⁻ b : ℝ, ∫⁻ z : ℝ, f (b + z, z) :=
    lintegral_lintegral_swap
      (hf.comp ((measurable_snd.add measurable_fst).prodMk measurable_fst)).aemeasurable
  have h4 : ∫⁻ b : ℝ, ∫⁻ z : ℝ, f (b + z, z) =
      ENNReal.ofReal (1 / 2) * ∫⁻ b : ℝ, ∫⁻ a : ℝ, f ((a + b) / 2, (a - b) / 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun b ↦ ?_
    let g : ℝ → ℝ≥0∞ := fun a ↦ f ((a + b) / 2, (a - b) / 2)
    have hgb : ∀ z : ℝ, f (b + z, z) = g (b + 2 * z) := fun z ↦ by
      simp only [g]; congr 1; exact Prod.ext (by ring) (by ring)
    simp_rw [hgb]
    rw [lintegral_comp_two_mul (fun u ↦ g (b + u)), lintegral_add_left_eq_self g b]
  have h5 : ∫⁻ b : ℝ, ∫⁻ a : ℝ, f ((a + b) / 2, (a - b) / 2) =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, f ((a + b) / 2, (a - b) / 2) :=
    lintegral_lintegral_swap
      (hf.comp ((((measurable_snd.add measurable_fst).div_const 2)).prodMk
        ((measurable_snd.sub measurable_fst).div_const 2))).aemeasurable
  rw [h1, h2, h3, h4, h5]

private def rieszAxisIntegrand (β t r : ℝ) (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  if 0 < u.1.1 ∧ u.2.1 ^ 2 + u.2.2 ^ 2 + u.1.2 ^ 2 < u.1.1 ^ 2 then
    ENNReal.ofReal (Real.exp (-(t * u.1.1 + r * u.1.2)) *
      (u.1.1 ^ 2 - (u.2.1 ^ 2 + u.2.2 ^ 2 + u.1.2 ^ 2)) ^ (β - 2))
  else 0

private lemma measurable_rieszAxisIntegrand (β t r : ℝ) :
    Measurable (rieszAxisIntegrand β t r) := by
  have hu11 : Continuous (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ u.1.1) :=
    continuous_fst.comp continuous_fst
  have hu12 : Continuous (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ u.1.2) :=
    continuous_snd.comp continuous_fst
  have hu21 : Continuous (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ u.2.1) :=
    continuous_fst.comp continuous_snd
  have hu22 : Continuous (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ u.2.2) :=
    continuous_snd.comp continuous_snd
  have hsq : Continuous (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ u.2.1 ^ 2 + u.2.2 ^ 2 + u.1.2 ^ 2) :=
    ((hu21.pow 2).add (hu22.pow 2)).add (hu12.pow 2)
  have hS : MeasurableSet {u : (ℝ × ℝ) × (ℝ × ℝ) |
      0 < u.1.1 ∧ u.2.1 ^ 2 + u.2.2 ^ 2 + u.1.2 ^ 2 < u.1.1 ^ 2} :=
    ((isOpen_lt continuous_const hu11).inter (isOpen_lt hsq (hu11.pow 2))).measurableSet
  have hexp : Continuous (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ Real.exp (-(t * u.1.1 + r * u.1.2))) :=
    Real.continuous_exp.comp
      (((continuous_const.mul hu11).add (continuous_const.mul hu12)).neg)
  exact (ENNReal.measurable_ofReal.comp <| hexp.measurable.mul
    (((hu11.pow 2).sub hsq).measurable.pow_const (β - 2))).ite hS measurable_const

private lemma rieszAxis_inner_b_pos {β t r a : ℝ} (hβ : 1 < β) (hrt : r < t) (ha : 0 < a)
    (w : ℝ × ℝ) :
    let A₀ : ℝ := (2 / (t - r)) ^ (β - 1) * Real.Gamma (β - 1)
    let K : ℝ := Real.exp (-((t + r) / 2 * a)) * a ^ (β - 2) * A₀
    let c : ℝ := (t - r) / (2 * a)
    ∫⁻ b : ℝ, rieszAxisIntegrand β t r (((a + b) / 2, (a - b) / 2), w) =
      ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-c * w.1 ^ 2)) *
        ENNReal.ofReal (Real.exp (-c * w.2 ^ 2)) := by
  intro A₀ K c
  have htr_pos : 0 < (t - r) / 2 := by linarith
  have hgam1 : 0 < Real.Gamma (β - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  let ρ₂ : ℝ := w.1 ^ 2 + w.2 ^ 2
  rw [← lintegral_add_right_eq_self
    (fun b ↦ rieszAxisIntegrand β t r (((a + b) / 2, (a - b) / 2), w)) (ρ₂ / a)]
  have hdiff : ∀ s : ℝ, ((a + (s + ρ₂ / a)) / 2) ^ 2 -
      (w.1 ^ 2 + w.2 ^ 2 + ((a - (s + ρ₂ / a)) / 2) ^ 2) = a * s := fun s ↦ by
    dsimp [ρ₂]; field_simp [ha.ne']; ring
  have hcond : ∀ s : ℝ, (0 < (a + (s + ρ₂ / a)) / 2 ∧
      w.1 ^ 2 + w.2 ^ 2 + ((a - (s + ρ₂ / a)) / 2) ^ 2 < ((a + (s + ρ₂ / a)) / 2) ^ 2) ↔
      0 < s := fun s ↦ ⟨fun ⟨_, h2⟩ ↦ pos_of_mul_pos_right (by linarith [hdiff s]) ha.le,
    fun hs ↦ ⟨by linarith [div_nonneg (show 0 ≤ ρ₂ by positivity) ha.le],
      by nlinarith [hdiff s, mul_pos ha hs]⟩⟩
  have hshift_eq : (fun s : ℝ ↦
        rieszAxisIntegrand β t r (((a + (s + ρ₂ / a)) / 2, (a - (s + ρ₂ / a)) / 2), w)) =
      (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦
        (ENNReal.ofReal (Real.exp (-((t + r) / 2 * a)) * a ^ (β - 2)) *
          ENNReal.ofReal (Real.exp (-c * w.1 ^ 2)) *
          ENNReal.ofReal (Real.exp (-c * w.2 ^ 2))) *
        ENNReal.ofReal (s ^ (β - 2) * Real.exp (-((t - r) / 2 * s)))) := by
    ext s; simp only [rieszAxisIntegrand, hcond s, Set.indicator, mem_Ioi]; split_ifs with hs
    · have hexp_arg : -(t * ((a + (s + ρ₂ / a)) / 2) + r * ((a - (s + ρ₂ / a)) / 2)) =
          -((t + r) / 2 * a) + (-c * w.1 ^ 2) + (-c * w.2 ^ 2) + -((t - r) / 2 * s) := by
        dsimp [ρ₂, c]; field_simp [ha.ne']; ring
      have hnn1 : 0 ≤ Real.exp (-((t + r) / 2 * a)) * a ^ (β - 2) :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ha.le _)
      have hnn2 : 0 ≤ Real.exp (-((t + r) / 2 * a)) * a ^ (β - 2) *
          Real.exp (-c * w.1 ^ 2) := mul_nonneg hnn1 (Real.exp_pos _).le
      have hnn3 : 0 ≤ Real.exp (-((t + r) / 2 * a)) * a ^ (β - 2) *
          Real.exp (-c * w.1 ^ 2) * Real.exp (-c * w.2 ^ 2) :=
        mul_nonneg hnn2 (Real.exp_pos _).le
      rw [hdiff s, hexp_arg, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.mul_rpow ha.le hs.le, ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2,
        ← ENNReal.ofReal_mul hnn3]
      congr 1; ring
    · rfl
  have hne : ENNReal.ofReal (Real.exp (-((t + r) / 2 * a)) * a ^ (β - 2)) *
      ENNReal.ofReal (Real.exp (-c * w.1 ^ 2)) *
      ENNReal.ofReal (Real.exp (-c * w.2 ^ 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  rw [hshift_eq, lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _ hne]
  have hgam := lintegral_gamma_ofReal (a := β - 1) (r := (t - r) / 2) (by linarith) htr_pos
  rw [show (β - 1) - 1 = β - 2 by ring,
    show 1 / ((t - r) / 2) = 2 / (t - r) by field_simp] at hgam
  rw [hgam, show ENNReal.ofReal K =
    ENNReal.ofReal (Real.exp (-((t + r) / 2 * a)) * a ^ (β - 2)) * ENNReal.ofReal A₀ from
    ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ha.le _))]
  ring

private lemma rieszAxis_inner_pos {β t r a : ℝ} (hβ : 1 < β) (hrt : r < t) (ha : 0 < a) :
    let A₀ : ℝ := (2 / (t - r)) ^ (β - 1) * Real.Gamma (β - 1)
    ∫⁻ w : ℝ × ℝ, ∫⁻ b : ℝ, rieszAxisIntegrand β t r (((a + b) / 2, (a - b) / 2), w) =
      ENNReal.ofReal (A₀ * (2 * Real.pi / (t - r)) *
        (a ^ (β - 1) * Real.exp (-((t + r) / 2 * a)))) := by
  intro A₀
  have htr0 : 0 < t - r := by linarith
  have hgam1 : 0 < Real.Gamma (β - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  let K : ℝ := Real.exp (-((t + r) / 2 * a)) * a ^ (β - 2) * A₀
  let c : ℝ := (t - r) / (2 * a)
  have hc : 0 < c := by dsimp [c]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  simp_rw [rieszAxis_inner_b_pos hβ hrt ha]
  have hmeas_w : Measurable (fun w : ℝ × ℝ ↦
      ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-c * w.1 ^ 2)) *
        ENNReal.ofReal (Real.exp (-c * w.2 ^ 2))) :=
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2))).measurable)).mul
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2))).measurable)
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_w.aemeasurable]
  have hgauss := lintegral_gaussian_ofReal hc
  have hprod_eval : ∀ y₁ : ℝ, ∫⁻ y₂ : ℝ, ENNReal.ofReal K *
        ENNReal.ofReal (Real.exp (-c * y₁ ^ 2)) * ENNReal.ofReal (Real.exp (-c * y₂ ^ 2)) =
      (ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt (Real.pi / c))) *
        ENNReal.ofReal (Real.exp (-c * y₁ ^ 2)) := fun y₁ ↦ by
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      hgauss]
    ring
  simp_rw [hprod_eval]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    hgauss, mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    Real.mul_self_sqrt (div_nonneg Real.pi_pos.le hc.le), ← ENNReal.ofReal_mul hK]
  congr 1
  have ha_pow : a ^ (β - 2) * a = a ^ (β - 1) := by
    calc a ^ (β - 2) * a = a ^ (β - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ ((β - 2) + 1) := (Real.rpow_add ha _ _).symm
      _ = a ^ (β - 1) := by ring_nf
  have hfrac : Real.pi / c = (2 * Real.pi / (t - r)) * a := by
    dsimp [c]; field_simp [ha.ne', htr0.ne']
  rw [hfrac]; dsimp [K]; rw [← ha_pow]; ring

private lemma rieszAxis_inner_nonpos {β t r a : ℝ} (ha : ¬ 0 < a) :
    ∫⁻ w : ℝ × ℝ, ∫⁻ b : ℝ, rieszAxisIntegrand β t r (((a + b) / 2, (a - b) / 2), w) = 0 := by
  have hzero : ∀ w : ℝ × ℝ, ∀ b : ℝ,
      rieszAxisIntegrand β t r (((a + b) / 2, (a - b) / 2), w) = 0 := fun w b ↦ by
    dsimp only [rieszAxisIntegrand]
    refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ ?_
    have : 0 < a * b := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    nlinarith
  simp_rw [hzero]; simp

private lemma rieszAxis_const_alg {β t r : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    1 / 2 * ((2 / (t - r)) ^ (β - 1) * Real.Gamma (β - 1) * (2 * Real.pi / (t - r)) *
        ((2 / (t + r)) ^ β * Real.Gamma β)) =
      rieszConst β * (t ^ 2 - r ^ 2) ^ (-β) := by
  have htr0 : 0 < 2 / (t - r) := div_pos (by norm_num) (by linarith)
  have htp0 : 0 < 2 / (t + r) := div_pos (by norm_num) (by linarith)
  have h1 : (2 / (t - r)) ^ (β - 1) * (2 / (t - r)) = (2 / (t - r)) ^ β := by
    calc (2 / (t - r)) ^ (β - 1) * (2 / (t - r))
        = (2 / (t - r)) ^ (β - 1) * (2 / (t - r)) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (2 / (t - r)) ^ ((β - 1) + 1) := (Real.rpow_add htr0 _ _).symm
      _ = (2 / (t - r)) ^ β := by ring_nf
  have h2 : (2 / (t - r)) ^ β * (2 / (t + r)) ^ β = (4 / (t ^ 2 - r ^ 2)) ^ β := by
    rw [← Real.mul_rpow htr0.le htp0.le]
    congr 1; field_simp [(by linarith : t - r ≠ 0), (by linarith : t + r ≠ 0),
      (by nlinarith : t ^ 2 - r ^ 2 ≠ 0)]; ring
  have h3 : (4 / (t ^ 2 - r ^ 2)) ^ β = (2 : ℝ) ^ (2 * β) * (t ^ 2 - r ^ 2) ^ (-β) := by
    rw [Real.div_rpow (by norm_num) (by nlinarith : (0 : ℝ) ≤ t ^ 2 - r ^ 2),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      Real.rpow_neg (by nlinarith : (0 : ℝ) ≤ t ^ 2 - r ^ 2), div_eq_mul_inv]
  have h4 : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * β) = (2 : ℝ) ^ (2 * β - 1) := by
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * β)
        = (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * β - 1) * (2 : ℝ) ^ (1 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 2; ring
      _ = (2 : ℝ) ^ (2 * β - 1) := by rw [Real.rpow_one]; ring
  unfold rieszConst
  calc 1 / 2 * ((2 / (t - r)) ^ (β - 1) * Real.Gamma (β - 1) * (2 * Real.pi / (t - r)) *
          ((2 / (t + r)) ^ β * Real.Gamma β))
      = Real.pi * ((1 / 2) * (((2 / (t - r)) ^ (β - 1) * (2 / (t - r))) * (2 / (t + r)) ^ β)) *
          Real.Gamma (β - 1) * Real.Gamma β := by ring
    _ = Real.pi * (((1 / 2) * (2 : ℝ) ^ (2 * β)) * (t ^ 2 - r ^ 2) ^ (-β)) *
          Real.Gamma (β - 1) * Real.Gamma β := by rw [h1, h2, h3]; ring
    _ = Real.pi * (2 : ℝ) ^ (2 * β - 1) * Real.Gamma (β - 1) * Real.Gamma β *
          (t ^ 2 - r ^ 2) ^ (-β) := by rw [h4]; ring

private lemma rieszIntegral_axis {β t r : ℝ} (hβ : 1 < β) (hr : 0 ≤ r) (hrt : r < t) :
    ∫⁻ q : ℝ × (Fin 3 → ℝ) in lorentzCone4,
        ENNReal.ofReal (Real.exp (-(t * q.1 + r * q.2 2)) *
          (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2)) =
      ENNReal.ofReal (rieszConst β * (t ^ 2 - r ^ 2) ^ (-β)) := by
  let F : ℝ × (Fin 3 → ℝ) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.exp (-(t * q.1 + r * q.2 2)) *
      (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2))
  have hF_meas : Measurable F := by
    have hq2 : Continuous (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 2) :=
      (continuous_apply (2 : Fin 3)).comp continuous_snd
    have h1 : Continuous (fun q : ℝ × (Fin 3 → ℝ) ↦ -(t * q.1 + r * q.2 2)) :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul hq2)).neg
    exact ENNReal.measurable_ofReal.comp <|
      (Real.continuous_exp.comp h1).measurable.mul
        (((continuous_fst.pow 2).sub continuous_sum_sq3).measurable.pow_const (β - 2))
  have hG_meas := measurable_rieszAxisIntegrand β t r
  let I₂ : ℝ × ℝ → ℝ≥0∞ := fun pz ↦ ∫⁻ w : ℝ × ℝ, rieszAxisIntegrand β t r (pz, w)
  have hstep0 : ∫⁻ q in lorentzCone4, F q = ∫⁻ p₀ : ℝ, ∫⁻ z : ℝ, I₂ (p₀, z) := by
    rw [← lintegral_indicator measurableSet_lorentzCone4]
    change ∫⁻ q : ℝ × (Fin 3 → ℝ), lorentzCone4.indicator F q ∂(volume.prod volume) = _
    rw [lintegral_prod _ (hF_meas.indicator measurableSet_lorentzCone4).aemeasurable]
    refine lintegral_congr fun p₀ ↦ ?_
    have hmeas_p : Measurable (fun p : Fin 3 → ℝ ↦ lorentzCone4.indicator F (p₀, p)) :=
      (hF_meas.indicator measurableSet_lorentzCone4).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_fin3_eq_iterated hmeas_p]
    refine lintegral_congr fun z ↦ ?_
    have hG_z : AEMeasurable (fun w : ℝ × ℝ ↦ rieszAxisIntegrand β t r ((p₀, z), w))
        (volume.prod volume) :=
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    change _ = ∫⁻ w : ℝ × ℝ, rieszAxisIntegrand β t r ((p₀, z), w) ∂(volume.prod volume)
    rw [lintegral_prod _ hG_z]
    refine lintegral_congr fun y₁ ↦ lintegral_congr fun y₂ ↦ ?_
    simp only [Set.indicator, lorentzCone4, mem_ofPred_eq, F, rieszAxisIntegrand, vec3,
      Fin.sum_univ_three]
  rw [hstep0, lintegral_plane_rot_half hG_meas.lintegral_prod_right']
  have htr0 : 0 < t - r := by linarith
  have htp_pos : 0 < (t + r) / 2 := by linarith
  have hgam1 : 0 < Real.Gamma (β - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hgam2 : 0 < Real.Gamma β := Real.Gamma_pos_of_pos (by linarith)
  let A₀ : ℝ := (2 / (t - r)) ^ (β - 1) * Real.Gamma (β - 1)
  have hA₀ : 0 < A₀ := by positivity
  have hinner_a : ∀ a : ℝ, ∫⁻ b : ℝ, I₂ ((a + b) / 2, (a - b) / 2) =
      if 0 < a then ENNReal.ofReal (A₀ * (2 * Real.pi / (t - r)) *
        (a ^ (β - 1) * Real.exp (-((t + r) / 2 * a)))) else 0 := by
    intro a
    have hGa_meas : Measurable (fun bw : ℝ × (ℝ × ℝ) ↦
        rieszAxisIntegrand β t r (((a + bw.1) / 2, (a - bw.1) / 2), bw.2)) :=
      hG_meas.comp (((((measurable_const.add measurable_fst).div_const 2).prodMk
        ((measurable_const.sub measurable_fst).div_const 2))).prodMk measurable_snd)
    rw [show (∫⁻ b : ℝ, I₂ ((a + b) / 2, (a - b) / 2)) =
        ∫⁻ b : ℝ, ∫⁻ w : ℝ × ℝ, rieszAxisIntegrand β t r (((a + b) / 2, (a - b) / 2), w) from rfl,
      lintegral_lintegral_swap hGa_meas.aemeasurable]
    by_cases ha : 0 < a
    · simp only [ha, ↓reduceIte]; exact rieszAxis_inner_pos hβ hrt ha
    · simp only [ha, ↓reduceIte]; exact rieszAxis_inner_nonpos ha
  rw [lintegral_congr hinner_a]
  have hgam_a := lintegral_gamma_ofReal (a := β) (r := (t + r) / 2) (by linarith) htp_pos
  rw [show 1 / ((t + r) / 2) = 2 / (t + r) by field_simp] at hgam_a
  have hsplit : (fun a : ℝ ↦ if 0 < a then ENNReal.ofReal (A₀ * (2 * Real.pi / (t - r)) *
      (a ^ (β - 1) * Real.exp (-((t + r) / 2 * a)))) else 0) =
      (Ioi (0 : ℝ)).indicator (fun a : ℝ ↦ ENNReal.ofReal (A₀ * (2 * Real.pi / (t - r))) *
        ENNReal.ofReal (a ^ (β - 1) * Real.exp (-((t + r) / 2 * a)))) := by
    ext a; simp only [Set.indicator, mem_Ioi]; split_ifs with ha
    · rw [← ENNReal.ofReal_mul (by positivity)]
    · rfl
  rw [hsplit, lintegral_indicator measurableSet_Ioi,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hgam_a,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; exact rieszAxis_const_alg hr hrt

private lemma rieszIntegral_eval {β t : ℝ} {v : Fin 3 → ℝ} (hβ : 1 < β) (ht : 0 < t)
    (hvt : ∑ i : Fin 3, (v i) ^ 2 < t ^ 2) :
    ∫⁻ q : ℝ × (Fin 3 → ℝ) in lorentzCone4,
        ENNReal.ofReal (Real.exp (-(t * q.1 + ∑ i : Fin 3, v i * q.2 i)) *
          (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2)) =
      ENNReal.ofReal (rieszConst β * (t ^ 2 - ∑ i : Fin 3, (v i) ^ 2) ^ (-β)) := by
  let e : ℝ × (Fin 3 → ℝ) ≃ₜ ℝ × (Fin 3 → ℝ) :=
    (Homeomorph.refl ℝ).prodCongr (householderEquiv v).toContinuousLinearEquiv.toHomeomorph
  have hmp : MeasurePreserving e volume volume :=
    (MeasurePreserving.id volume).prod (householderEquiv_measurePreserving v)
  let F : ℝ × (Fin 3 → ℝ) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.exp (-(t * q.1 + ∑ i : Fin 3, v i * q.2 i)) *
      (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2))
  set r := Real.sqrt (∑ i : Fin 3, (v i) ^ 2)
  have hr_sq : r ^ 2 = ∑ i : Fin 3, (v i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hrt : r < t := by nlinarith [hr_sq, Real.sqrt_nonneg (∑ i : Fin 3, (v i) ^ 2), ht]
  have hchg : ∫⁻ q in lorentzCone4, F q = ∫⁻ q in lorentzCone4,
      ENNReal.ofReal (Real.exp (-(t * q.1 + r * q.2 2)) *
        (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2)) := by
    rw [← lintegral_indicator measurableSet_lorentzCone4,
      ← lintegral_indicator measurableSet_lorentzCone4,
      ← hmp.lintegral_comp_emb e.measurableEmbedding (lorentzCone4.indicator F)]
    refine lintegral_congr fun ⟨p₀, p⟩ ↦ ?_
    change lorentzCone4.indicator F (p₀, householderEquiv v p) = _
    have hmem : (p₀, householderEquiv v p) ∈ lorentzCone4 ↔ (p₀, p) ∈ lorentzCone4 := by
      simp only [lorentzCone4, mem_ofPred_eq, householderEquiv_sum_sq]
    by_cases hq : (p₀, p) ∈ lorentzCone4
    · rw [Set.indicator_of_mem (hmem.mpr hq), Set.indicator_of_mem hq]
      simp only [F, householderEquiv_sum_sq, householderEquiv_dot_v, r]
    · rw [Set.indicator_of_notMem (mt hmem.mp hq), Set.indicator_of_notMem hq]
  rw [hchg, rieszIntegral_axis hβ (Real.sqrt_nonneg _) hrt, hr_sq]

/-! ### 3. Sufficiency: Complete Monotonicity for `β = 0 ∨ 1 ≤ β` -/

/-- Closure of the open positive orthant `piPosCone 4` is the nonnegative orthant
`piNonnegCone 4`. -/
theorem closure_piPosCone_eq :
    closure (piPosCone 4 : Set (Fin 4 → ℝ)) = (piNonnegCone 4 : Set (Fin 4 → ℝ)) := by
  have hpos : (piPosCone 4 : Set (Fin 4 → ℝ)) = Set.univ.pi fun _ : Fin 4 ↦ Ioi (0 : ℝ) := by
    ext z
    simp only [SetLike.mem_coe, mem_piPosCone, Set.mem_pi, mem_univ, mem_Ioi, forall_true_left]
  have hnonneg : (piNonnegCone 4 : Set (Fin 4 → ℝ)) =
      Set.univ.pi fun _ : Fin 4 ↦ Ici (0 : ℝ) := by
    ext z
    simp only [SetLike.mem_coe, mem_piNonnegCone, Set.mem_pi, mem_univ, mem_Ici, forall_true_left]
  rw [hpos, hnonneg, closure_pi_set]; simp [closure_Ioi]

/-- Local congruence of `iteratedFDeriv` for functions eventually equal on a neighborhood. -/
theorem eventuallyEq_iteratedFDeriv_local {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    ∀ {f g : E → F} {x : E}, f =ᶠ[𝓝 x] g → iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  induction k with
  | zero => intro f g x hfg; ext v; simp [hfg.self_of_nhds]
  | succ k ih =>
    intro f g x hfg; ext v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp hfg
    rw [Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact ih (Filter.eventually_of_mem (hU_open.mem_nhds hy) fun z hz ↦ hU_sub z hz))]

private lemma elemSymmTwo4_rpow_neg_shift_eq_laplaceConeTransform {β : ℝ} (hβ : 1 < β)
    {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ (piPosCone 4 : Set (Fin 4 → ℝ))) :
    ∃ μ : Measure ((Fin 4 → ℝ) →L[ℝ] ℝ), IsFiniteMeasure μ ∧
      ∀ y ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ)),
        elemSymmTwo4 (x₀ + y) ^ (-β) = laplaceConeTransform (piPosCone 4) μ y := by
  let c : ℝ := (2 : ℝ) ^ β * (rieszConst β)⁻¹
  have hc_pos : 0 < c := mul_pos (by positivity) (inv_pos.mpr (rieszConst_pos hβ))
  let φ : ℝ × (Fin 3 → ℝ) → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun q ↦ lorentzDualCLM q.1 q.2
  let w : ℝ × (Fin 3 → ℝ) → ℝ≥0∞ := lorentzCone4.indicator fun q ↦
    ENNReal.ofReal (c * Real.exp (-φ q x₀) * (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2))
  have hw_meas : Measurable w :=
    (ENNReal.measurable_ofReal.comp <|
      (continuous_const.mul (Real.continuous_exp.comp
        (((ContinuousLinearMap.apply ℝ ℝ x₀).continuous.comp
          continuous_lorentzDualCLM).neg))).measurable.mul
      (((continuous_fst.pow 2).sub continuous_sum_sq3).measurable.pow_const (β - 2))).indicator
      measurableSet_lorentzCone4
  let ν : Measure (ℝ × (Fin 3 → ℝ)) := volume.withDensity w
  let μ : Measure ((Fin 4 → ℝ) →L[ℝ] ℝ) := ν.map φ
  have hval : ∀ y ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ)),
      ∫⁻ q : ℝ × (Fin 3 → ℝ), ENNReal.ofReal (Real.exp (-φ q y)) ∂ν =
        ENNReal.ofReal (elemSymmTwo4 (x₀ + y) ^ (-β)) := by
    intro y hy
    have hxy : x₀ + y ∈ (piPosCone 4 : Set (Fin 4 → ℝ)) := fun i ↦ by
      have h1 := hx₀ i; have h2 := hy i; change 0 < x₀ i + y i; linarith
    have hφ_meas : Measurable (fun q : ℝ × (Fin 3 → ℝ) ↦ ENNReal.ofReal (Real.exp (-φ q y))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
        (((ContinuousLinearMap.apply ℝ ℝ y).continuous.comp
          continuous_lorentzDualCLM).neg)).measurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable hφ_meas.aemeasurable]
    have hrew : (w * fun q : ℝ × (Fin 3 → ℝ) ↦ ENNReal.ofReal (Real.exp (-φ q y))) =
        lorentzCone4.indicator (fun q ↦ ENNReal.ofReal c * ENNReal.ofReal
          (Real.exp (-(lorentzT (x₀ + y) * q.1 + ∑ i : Fin 3, lorentzV (x₀ + y) i * q.2 i)) *
            (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2))) := by
      ext q; simp only [Pi.mul_apply, w, Set.indicator]; split_ifs with hq
      · have hdiff : 0 ≤ q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2 := sub_nonneg.mpr hq.2.le
        have hlin : -φ q x₀ + -φ q y =
            -(lorentzT (x₀ + y) * q.1 + ∑ i : Fin 3, lorentzV (x₀ + y) i * q.2 i) := by
          rw [show -φ q x₀ + -φ q y = -φ q (x₀ + y) by rw [map_add]; ring, lorentzDualCLM_apply]
          simp only [Fin.sum_univ_three]; ring
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc_pos.le]
        congr 1
        rw [show c * Real.exp (-φ q x₀) * (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2) *
            Real.exp (-φ q y) = c * ((Real.exp (-φ q x₀) * Real.exp (-φ q y)) *
            (q.1 ^ 2 - ∑ i : Fin 3, (q.2 i) ^ 2) ^ (β - 2)) by ring, ← Real.exp_add, hlin]
      · simp
    rw [hrew, lintegral_indicator measurableSet_lorentzCone4,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      rieszIntegral_eval hβ (lorentzT_pos_of_mem_piPosCone hxy) (lorentzV_sq_lt_lorentzT_sq hxy),
      ← ENNReal.ofReal_mul hc_pos.le, lorentzT_sq_sub_lorentzV_sq_eq (x₀ + y)]
    congr 1
    rw [Real.mul_rpow (by norm_num) (elemSymmTwo4_pos_of_mem_piPosCone hxy).le,
      Real.rpow_neg (by norm_num)]
    dsimp [c]; field_simp [(rieszConst_pos hβ).ne', (by positivity : (2 : ℝ) ^ β ≠ 0)]
  have hν_fin : IsFiniteMeasure ν := ⟨by
    have h0 := hval 0 (zero_mem_piNonnegCone 4)
    have h1 : ∫⁻ q : ℝ × (Fin 3 → ℝ), ENNReal.ofReal (Real.exp (-φ q 0)) ∂ν = ν univ := by
      simp [map_zero]
    rw [← h1, h0]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨μ, Measure.isFiniteMeasure_map ν φ, fun y hy ↦ ?_⟩
  rw [laplaceConeTransform_apply]
  have hpre_meas :
      MeasurableSet (φ ⁻¹' (dualCone (piPosCone 4) : Set ((Fin 4 → ℝ) →L[ℝ] ℝ))ᶜ) :=
    continuous_lorentzDualCLM.measurable (isClosed_dualCone (piPosCone 4)).measurableSet.compl
  have hsupp : μ (dualCone (piPosCone 4) : Set ((Fin 4 → ℝ) →L[ℝ] ℝ))ᶜ = 0 := by
    rw [Measure.map_apply continuous_lorentzDualCLM.measurable
      (isClosed_dualCone (piPosCone 4)).measurableSet.compl, withDensity_apply _ hpre_meas]
    exact setLIntegral_eq_zero hpre_meas fun q hq ↦
      Set.indicator_of_notMem (fun (hql : q ∈ lorentzCone4) ↦
        hq (lorentzDualCLM_mem_dualCone hql.1.le hql.2.le)) _
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
  have hcont_exp : Continuous (fun ℓ : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ Real.exp (-ℓ y)) :=
    Real.continuous_exp.comp ((ContinuousLinearMap.apply ℝ ℝ y).continuous.neg)
  have hint_exp : Integrable (fun ℓ : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ Real.exp (-ℓ y)) μ :=
    Integrable.of_bound hcont_exp.aestronglyMeasurable 1 (by
      filter_upwards [ae_iff.mpr hsupp] with ℓ hℓ
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact nonneg_on_closure_of_mem_dualCone hℓ (by rwa [closure_piPosCone_eq]))
  have hmap : ∫⁻ ℓ : (Fin 4 → ℝ) →L[ℝ] ℝ, ENNReal.ofReal (Real.exp (-ℓ y)) ∂μ =
      ∫⁻ q : ℝ × (Fin 3 → ℝ), ENNReal.ofReal (Real.exp (-φ q y)) ∂ν :=
    lintegral_map (ENNReal.measurable_ofReal.comp hcont_exp.measurable)
      continuous_lorentzDualCLM.measurable
  have heq_ofReal : ENNReal.ofReal (∫ ℓ, Real.exp (-ℓ y) ∂μ) =
      ENNReal.ofReal (elemSymmTwo4 (x₀ + y) ^ (-β)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_exp
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hmap, hval y hy]
  have hxy : x₀ + y ∈ (piPosCone 4 : Set (Fin 4 → ℝ)) := fun i ↦ by
    have h1 := hx₀ i; have h2 := hy i; change 0 < x₀ i + y i; linarith
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (Real.rpow_nonneg (elemSymmTwo4_pos_of_mem_piPosCone hxy).le _)).mp heq_ofReal).symm

private lemma elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_of_gt_one {β : ℝ} (hβ : 1 < β) :
    IsCompletelyMonotoneOnCone (piPosCone 4) (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β)) := by
  refine ⟨fun x hx ↦ Real.rpow_nonneg (elemSymmTwo4_pos_of_mem_piPosCone hx).le _,
    ContDiffOn.rpow_const_of_ne contDiff_elemSymmTwo4.contDiffOn fun x hx ↦
      (elemSymmTwo4_pos_of_mem_piPosCone hx).ne', fun k hk a ha v hv ↦ ?_⟩
  let x₀ : Fin 4 → ℝ := (1 / 2 : ℝ) • a
  have hx₀ : x₀ ∈ (piPosCone 4 : Set (Fin 4 → ℝ)) := (piPosCone 4).smul_mem (by norm_num) ha
  obtain ⟨μ, hμ_fin, hμ_eq⟩ := elemSymmTwo4_rpow_neg_shift_eq_laplaceConeTransform hβ hx₀
  have hsign := (laplaceConeTransform_isCompletelyMonotoneOnClosureCone
    (C := piPosCone 4) (isOpen_piPosSet 4) μ).2.2.2 k hk x₀ hx₀ v hv
  have heq_nhds : (fun y : Fin 4 → ℝ ↦ elemSymmTwo4 (x₀ + y) ^ (-β)) =ᶠ[𝓝 x₀]
      laplaceConeTransform (piPosCone 4) μ := by
    filter_upwards [(isOpen_piPosSet 4).mem_nhds hx₀] with y hy
    exact hμ_eq y fun i ↦ (hy i).le
  have hiter_eq : iteratedFDeriv ℝ k (laplaceConeTransform (piPosCone 4) μ) x₀ =
      iteratedFDeriv ℝ k (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β)) a := by
    rw [← eventuallyEq_iteratedFDeriv_local k heq_nhds,
      iteratedFDeriv_comp_add_left (f := fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β)),
      show x₀ + x₀ = a by ext i; simp only [x₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
  rwa [hiter_eq] at hsign

private lemma iteratedFDeriv_prod_right {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E₁ × E₂)} (hU : IsOpen U) :
    ∀ (k : ℕ) {f : E₁ × E₂ → F}, ContDiffOn ℝ ∞ f U →
      ∀ {a : E₁} {x : E₂}, (a, x) ∈ U → ∀ v : Fin k → E₂,
        iteratedFDeriv ℝ k (fun y : E₂ ↦ f (a, y)) x v =
          iteratedFDeriv ℝ k f (a, x) (fun i ↦ (0, v i)) := by
  intro k; induction k with
  | zero => intro f _ a x _ v; simp
  | succ k ih =>
    intro f hf a x hax v
    have hopen_x : IsOpen {y : E₂ | (a, y) ∈ U} :=
      hU.preimage (continuous_const.prodMk continuous_id)
    have hfd_f : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
    let evR : ((E₁ × E₂) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (0, v (Fin.last k))
    let evL : (E₂ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (v (Fin.last k))
    have hfd_eval : ContDiffOn ℝ ∞ (fun q : E₁ × E₂ ↦ fderiv ℝ f q (0, v (Fin.last k))) U :=
      evR.contDiff.comp_contDiffOn hfd_f
    have hfa_cd : ContDiffOn ℝ ∞ (fun y : E₂ ↦ f (a, y)) {y : E₂ | (a, y) ∈ U} :=
      hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ hy
    have hfa_fd : ContDiffOn ℝ ∞ (fderiv ℝ (fun y : E₂ ↦ f (a, y))) {y : E₂ | (a, y) ∈ U} :=
      hfa_cd.fderiv_of_isOpen hopen_x (m := ∞) (by simp)
    have heq_f : (fun y : E₂ ↦ fderiv ℝ (fun z : E₂ ↦ f (a, z)) y (v (Fin.last k))) =ᶠ[𝓝 x]
        fun y : E₂ ↦ fderiv ℝ f (a, y) (0, v (Fin.last k)) := by
      filter_upwards [hopen_x.mem_nhds hax] with y hy
      have hd := ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
      have hpair : HasFDerivAt (fun z : E₂ ↦ (a, z)) (ContinuousLinearMap.inr ℝ E₁ E₂) y :=
        ((hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)).congr_fderiv (by ext z <;> simp)
      have hcomp := (hd.comp y hpair).fderiv
      exact congrArg (fun L ↦ L (v (Fin.last k))) hcomp
    have hclm_l :
        iteratedFDeriv ℝ k (fderiv ℝ (fun z : E₂ ↦ f (a, z))) x (Fin.init v) (v (Fin.last k)) =
          iteratedFDeriv ℝ k (fun y : E₂ ↦ fderiv ℝ (fun z : E₂ ↦ f (a, z)) y (v (Fin.last k)))
            x (Fin.init v) :=
      (congrArg (fun M ↦ M (Fin.init v)) (evL.iteratedFDeriv_comp_left
        ((hfa_fd.contDiffAt (hopen_x.mem_nhds hax)).of_le (by exact_mod_cast le_top)) le_rfl)).symm
    have hclm_r :
        iteratedFDeriv ℝ k (fderiv ℝ f) (a, x) (Fin.init fun i ↦ (0, v i)) (0, v (Fin.last k)) =
          iteratedFDeriv ℝ k (fun q : E₁ × E₂ ↦ fderiv ℝ f q (0, v (Fin.last k))) (a, x)
            (Fin.init fun i ↦ (0, v i)) :=
      (congrArg (fun M ↦ M (Fin.init fun i ↦ (0, v i))) (evR.iteratedFDeriv_comp_left
        ((hfd_f.contDiffAt (hU.mem_nhds hax)).of_le (by exact_mod_cast le_top)) le_rfl)).symm
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
      hclm_l, hclm_r, eventuallyEq_iteratedFDeriv_local k heq_f, ih hfd_eval hax (Fin.init v)]
    rfl

private lemma continuous_iteratedFDeriv_elemSymmTwo4_rpow_neg (k : ℕ) {x : Fin 4 → ℝ}
    (hx : x ∈ (piPosCone 4 : Set (Fin 4 → ℝ))) (v : Fin k → (Fin 4 → ℝ)) :
    Continuous (fun β : ℝ ↦
      iteratedFDeriv ℝ k (fun y : Fin 4 → ℝ ↦ elemSymmTwo4 y ^ (-β)) x v) := by
  let F : ℝ × (Fin 4 → ℝ) → ℝ := fun q ↦ elemSymmTwo4 q.2 ^ (-q.1)
  have hF_cd : ContDiffOn ℝ ∞ F (univ ×ˢ (piPosCone 4 : Set (Fin 4 → ℝ))) := by
    have he₂_cd : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 4 → ℝ) ↦ elemSymmTwo4 q.2)
        (univ ×ˢ (piPosCone 4 : Set (Fin 4 → ℝ))) :=
      (contDiff_elemSymmTwo4.comp contDiff_snd).contDiffOn
    refine (((contDiff_fst.neg.contDiffOn).mul (he₂_cd.log fun q hq ↦
      (elemSymmTwo4_pos_of_mem_piPosCone hq.2).ne')).exp).congr fun q hq ↦ ?_
    dsimp [F]; rw [Real.rpow_def_of_pos (elemSymmTwo4_pos_of_mem_piPosCone hq.2), mul_comm]
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ (piPosCone 4 : Set (Fin 4 → ℝ))) :=
    isOpen_univ.prod (isOpen_piPosSet 4)
  simp_rw [show ∀ β : ℝ, iteratedFDeriv ℝ k (fun y : Fin 4 → ℝ ↦ elemSymmTwo4 y ^ (-β)) x v =
      iteratedFDeriv ℝ k F (β, x) (fun i ↦ (0, v i)) from
    fun β ↦ iteratedFDeriv_prod_right hopen k hF_cd ⟨mem_univ β, hx⟩ v]
  have hcont_line : Continuous (fun β : ℝ ↦ iteratedFDeriv ℝ k F (β, x)) := by
    rw [continuous_iff_continuousAt]; intro β
    exact (((hF_cd.contDiffAt (hopen.mem_nhds ⟨mem_univ β, hx⟩)).of_le
      (by exact_mod_cast le_top)).continuousAt_iteratedFDeriv le_rfl).comp
      (continuous_id.prodMk continuous_const).continuousAt
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × (Fin 4 → ℝ)) ℝ
    (fun i ↦ (0, v i))).continuous.comp hcont_line

/-- Sufficiency direction of Example 2 (Scott–Sokal, Cor. 1.6): for `β = 0 ∨ 1 ≤ β`,
`x ↦ elemSymmTwo4 x ^ (-β)` is completely monotone on `piPosCone 4`. -/
theorem elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_of_zero_or_ge_one {β : ℝ}
    (hβ : β = 0 ∨ 1 ≤ β) :
    IsCompletelyMonotoneOnCone (piPosCone 4) (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β)) := by
  rcases hβ with rfl | h1
  · have hconst : (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-(0 : ℝ))) = fun _ ↦ (1 : ℝ) := by
      ext x; simp
    rw [hconst]
    refine ⟨fun _ _ ↦ zero_le_one, contDiffOn_const, fun k hk x _ v _ ↦ ?_⟩
    rw [iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]; simp
  · rcases eq_or_lt_of_le h1 with rfl | hgt
    · refine ⟨fun x hx ↦ Real.rpow_nonneg (elemSymmTwo4_pos_of_mem_piPosCone hx).le _,
        ContDiffOn.rpow_const_of_ne contDiff_elemSymmTwo4.contDiffOn fun x hx ↦
          (elemSymmTwo4_pos_of_mem_piPosCone hx).ne', fun k hk x hx v hv ↦ ?_⟩
      have hcont_β : Continuous (fun b : ℝ ↦ (-1 : ℝ) ^ k *
          iteratedFDeriv ℝ k (fun y : Fin 4 → ℝ ↦ elemSymmTwo4 y ^ (-b)) x v) :=
        continuous_const.mul (continuous_iteratedFDeriv_elemSymmTwo4_rpow_neg k hx v)
      exact ge_of_tendsto (hcont_β.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun b hb ↦
          (elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_of_gt_one
            (mem_Ioi.mp hb)).2.2 k hk x hx v hv)
    · exact elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_of_gt_one hgt

end RieszIntegral

end Papers.arxiv_2501_13695
