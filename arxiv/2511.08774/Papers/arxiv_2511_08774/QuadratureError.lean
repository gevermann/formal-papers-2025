module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.DiscreteScheme

import PaperLib.NumericalAnalysis.Quadrature.LatticeCompact
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Quadrature Error Estimate Along Characteristics (`Q_{h,ε,Δs}`)

Formalization in Lean with standard axioms of the Section 3.4 quadrature error bound
`|u * ζ^h(x) - Π_h^{ε,Δs}(u)(x)| ≤ C (ε / h)^d` on compact subsets `X ⊂ ℝ^d_+` (equation
`(eq_bound_Dx)`) and the constant-function weight bound `(eq_Ds_rho2)` needed in the proof of
Theorem `th_cv_scheme`.

## Main declarations

* `Papers.arxiv_2511_08774.exists_quadrature_err_on_compact`: uniform `O((ε / h)^d)` quadrature
  error bound `(eq_bound_Dx)` for any `v ∈ C^d(Φ(Ω_ℓ))` on a compact subset
  `X ⊂ upperHalfSpace d` under `0 < h ≤ δ`, `0 < ε`, and `0 < Δs ≤ A ε`.
* `Papers.arxiv_2511_08774.exists_discrApprox_one_bound_on_compact`: uniform `(eq_Ds_rho2)`
  bound `|1 - discrApprox hd U a 1 ζ ℓ h ε Δs x| ≤ C_W (ε / h)^d` and
  `discrApprox hd U a 1 ζ ℓ h ε Δs x ≤ 1 + C_W B^d` for `ε ≤ B h`.

## Source correspondence

Formalizes the quadrature error estimate `(eq_bound_Dx)` and the rescaled-weight bound
`(eq_Ds_rho2)` in the proof of Theorem `th_cv_scheme` (Section 3.4) of R. Bailo, J. Binard,
P. Degond, P. Noble, *A Particle method for stationary transport equations*
(`arXiv:2511.08774v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval Nat NNReal

namespace Papers.arxiv_2511_08774

open TauCeti Quadrature

/-! ### 1. Lattice Index Equivalence, Anisotropic First-Coordinate Scaling, and Kernel Bounds -/

section QuadratureHelpers

variable {d : ℕ}

private def latticeEquiv (hd : 2 ≤ d) : (ℤ × (Fin (d - 1) → ℤ)) ≃ (Fin d → ℤ) where
  toFun p i := if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  invFun k := (k ⟨0, by omega⟩, fun r ↦ k ⟨r.1 + 1, by omega⟩)
  left_inv p := Prod.ext (by simp) (funext fun r ↦ by simp)
  right_inv k := by
    ext i
    by_cases h : i.1 = 0
    · dsimp only; rw [dite_eq_left h]; exact congrArg k (Fin.ext h.symm)
    · dsimp only; rw [dite_eq_right h]; exact congrArg k (Fin.ext (by dsimp only; omega))

private lemma firstCoord_latticePoint_latticeEquiv (hd : 2 ≤ d) (ε : ℝ) (j : ℤ)
    (m : Fin (d - 1) → ℤ) :
    firstCoord (Quadrature.latticePoint d ε (latticeEquiv hd (j, m))) = (j : ℝ) * ε := by
  rw [firstCoord_apply hd, Quadrature.latticePoint_apply]
  dsimp only [latticeEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_left rfl]

private lemma tailCoord_latticePoint_latticeEquiv (hd : 2 ≤ d) (ε : ℝ) (j : ℤ)
    (m : Fin (d - 1) → ℤ) :
    tailCoord (Quadrature.latticePoint d ε (latticeEquiv hd (j, m))) = transverseNode d ε m := by
  ext r
  rw [tailCoord_apply hd, Quadrature.latticePoint_apply, transverseNode_apply]
  dsimp only [latticeEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_right (Nat.succ_ne_zero r.1)]
  simp only [Nat.add_sub_cancel]

private def firstCoordScaleEquiv (hd : 2 ≤ d) {c : ℝ} (hc : c ≠ 0) :
    CoordinateSpace d ≃L[ℝ] CoordinateSpace d where
  toFun z := toCoord hd (c * firstCoord z) (tailCoord z)
  invFun z := toCoord hd (c⁻¹ * firstCoord z) (tailCoord z)
  map_add' z w := by
    have hf : firstCoord (z + w) = firstCoord z + firstCoord w := by
      simp only [firstCoord_apply hd, PiLp.add_apply]
    have ht : tailCoord (z + w) = tailCoord z + tailCoord w := by
      ext i; simp only [tailCoord_apply hd, PiLp.add_apply]
    rw [hf, ht, mul_add, toCoord_def, toCoord_def, toCoord_def, ← map_add, Prod.mk_add_mk]
  map_smul' r z := by
    have hf : firstCoord (r • z) = r * firstCoord z := by
      simp only [firstCoord_apply hd, PiLp.smul_apply, smul_eq_mul]
    have ht : tailCoord (r • z) = r • tailCoord z := by
      ext i; simp only [tailCoord_apply hd, PiLp.smul_apply, smul_eq_mul]
    rw [hf, ht, RingHom.id_apply, mul_left_comm, toCoord_def, toCoord_def, ← map_smul,
      Prod.smul_mk, smul_eq_mul]
  left_inv z := by
    dsimp only
    rw [firstCoord_toCoord hd, tailCoord_toCoord hd, inv_mul_cancel_left₀ hc,
      toCoord_firstCoord_tailCoord]
  right_inv z := by
    dsimp only
    rw [firstCoord_toCoord hd, tailCoord_toCoord hd, mul_inv_cancel_left₀ hc,
      toCoord_firstCoord_tailCoord]
  continuous_toFun :=
    (contDiff_toCoord hd (n := 0)).continuous.comp
      ((continuous_const.mul (continuous_firstCoord hd)).prodMk (continuous_tailCoord hd))
  continuous_invFun :=
    (contDiff_toCoord hd (n := 0)).continuous.comp
      ((continuous_const.mul (continuous_firstCoord hd)).prodMk (continuous_tailCoord hd))

private lemma firstCoordScaleEquiv_apply (hd : 2 ≤ d) {c : ℝ} (hc : c ≠ 0)
    (z : CoordinateSpace d) :
    firstCoordScaleEquiv hd hc z = toCoord hd (c * firstCoord z) (tailCoord z) := rfl

private lemma norm_firstCoordScaleEquiv_le (hd : 2 ≤ d) {c A : ℝ} (hc0 : 0 < c) (hcA : c ≤ A) :
    ‖(firstCoordScaleEquiv hd hc0.ne' : CoordinateSpace d →L[ℝ] CoordinateSpace d)‖ ≤ max 1 A := by
  let M : ℝ := max 1 A
  have hM1 : 1 ≤ M := le_max_left _ _
  have hcM : c ≤ M := hcA.trans (le_max_right _ _)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun w ↦ ?_
  let u : CoordinateSpace d := toCoord hd (c * firstCoord w) (tailCoord w)
  change ‖u‖ ≤ M * ‖w‖
  have hsq : ‖u‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k.1 = 0
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      have huk : u k = c * w k := by
        rw [hk0, ← firstCoord_apply hd u, ← firstCoord_apply hd w]
        exact firstCoord_toCoord hd (c * firstCoord w) (tailCoord w)
      rw [huk, Real.norm_eq_abs, abs_mul, abs_of_pos hc0, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hcM) (sq_nonneg _)
    · let r : Fin (d - 1) := ⟨k.1 - 1, by omega⟩
      have hkr : k = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have huk : u k = w k := by
        rw [hkr, ← tailCoord_apply hd u r, ← tailCoord_apply hd w r]
        exact congrArg (fun ξ : CoordinateSpace (d - 1) ↦ ξ r)
          (tailCoord_toCoord hd _ (tailCoord w))
      rw [huk, Real.norm_eq_abs, sq_abs]
      calc (w k) ^ 2 = 1 ^ 2 * (w k) ^ 2 := by ring
        _ ≤ M ^ 2 * (w k) ^ 2 :=
            mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hM1) (sq_nonneg _)
  nlinarith [norm_nonneg u, mul_nonneg hM0 (norm_nonneg w)]

private lemma integral_comp_firstCoordScaleEquiv (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 < c)
    {H : CoordinateSpace d → ℝ} (hH_cont : Continuous H) (hH_supp : HasCompactSupport H) :
    ∫ p : CoordinateSpace d, H (firstCoordScaleEquiv hd hc0.ne' p) =
      c⁻¹ * ∫ z : CoordinateSpace d, H z := by
  let e := coordEquiv hd
  have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_coordEquiv hd
  have h1 : ∫ p : CoordinateSpace d, H (firstCoordScaleEquiv hd hc0.ne' p) =
      ∫ q : ℝ × CoordinateSpace (d - 1), H (toCoord hd (c * q.1) q.2) := by
    rw [← hmp.integral_comp' (fun p ↦ H (firstCoordScaleEquiv hd hc0.ne' p))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    have heq : e.toHomeomorph.toMeasurableEquiv q = toCoord hd q.1 q.2 := rfl
    dsimp only
    rw [heq, firstCoordScaleEquiv_apply, firstCoord_toCoord hd, tailCoord_toCoord hd]
  have hint1 : Integrable (fun q : ℝ × CoordinateSpace (d - 1) ↦ H (toCoord hd (c * q.1) q.2)) := by
    have heq : (fun q : ℝ × CoordinateSpace (d - 1) ↦ H (toCoord hd (c * q.1) q.2)) =
        fun q ↦ H (firstCoordScaleEquiv hd hc0.ne' (e q)) := by
      ext q
      have hq : e q = toCoord hd q.1 q.2 := rfl
      rw [hq, firstCoordScaleEquiv_apply, firstCoord_toCoord hd, tailCoord_toCoord hd]
    rw [heq]
    let homeo := e.toHomeomorph.trans (firstCoordScaleEquiv hd hc0.ne').toHomeomorph
    exact (hH_cont.comp homeo.continuous).integrable_of_hasCompactSupport
      (hH_supp.comp_homeomorph homeo)
  have hint2 : Integrable (fun q : ℝ × CoordinateSpace (d - 1) ↦ H (toCoord hd q.1 q.2)) :=
    (hH_cont.comp e.continuous).integrable_of_hasCompactSupport
      (hH_supp.comp_homeomorph e.toHomeomorph)
  rw [h1, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint1]
  have hslice : ∀ ξ : CoordinateSpace (d - 1),
      ∫ t : ℝ, H (toCoord hd (c * t) ξ) = c⁻¹ * ∫ s : ℝ, H (toCoord hd s ξ) := fun ξ ↦ by
    have hsm := MeasureTheory.Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ)
      (fun s ↦ H (toCoord hd s ξ)) c (hR := hc0.le)
    simpa [Module.finrank_self, smul_eq_mul] using hsm
  simp_rw [hslice, MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_prod_symm _ hint2, ← MeasureTheory.Measure.volume_eq_prod]
  have h2 : ∫ q : ℝ × CoordinateSpace (d - 1), H (toCoord hd q.1 q.2) =
      ∫ z : CoordinateSpace d, H z := by
    rw [← hmp.integral_comp' H]
    rfl
  rw [h2]

private lemma continuousOn_radial_of_contDiff (hd : 2 ≤ d) {ζ : ℝ → ℝ}
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖)) :
    ContinuousOn ζ (Ici 0) := by
  let e₀ : CoordinateSpace d := toCoord hd 1 0
  have he₀ : ‖e₀‖ = 1 := by
    have h := norm_sub_toCoord_zero_tailCoord hd e₀
    rw [tailCoord_toCoord hd, firstCoord_toCoord hd] at h
    have h0 : toCoord hd 0 (0 : CoordinateSpace (d - 1)) = 0 := map_zero (coordEquiv hd)
    simpa [e₀, h0, abs_one] using h
  have hcont : Continuous (fun r : ℝ ↦ ζ ‖r • e₀‖) :=
    hζ_cd.continuous.comp (continuous_id.smul continuous_const)
  refine hcont.continuousOn.congr fun r hr ↦ ?_
  dsimp only
  rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr]

private lemma scaledKernel_sub_eq (d : ℕ) (ζ : ℝ → ℝ) {h : ℝ} (hh : 0 < h)
    (x y : CoordinateSpace d) :
    scaledKernel d ζ h (x - y) = h⁻¹ ^ d * ζ ‖-h⁻¹ • x + h⁻¹ • y‖ := by
  rw [scaledKernel_apply]
  congr 2
  have hvec : -h⁻¹ • x + h⁻¹ • y = -(h⁻¹ • (x - y)) := by
    rw [smul_sub, neg_sub, sub_eq_add_neg, neg_smul, add_comm]
  rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]

private lemma contDiff_scaledKernel_sub {ζ : ℝ → ℝ}
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖)) {h : ℝ} (hh : 0 < h)
    (x : CoordinateSpace d) :
    ContDiff ℝ d (fun y : CoordinateSpace d ↦ scaledKernel d ζ h (x - y)) := by
  have heq : (fun y : CoordinateSpace d ↦ scaledKernel d ζ h (x - y)) =
      fun y ↦ h⁻¹ ^ d * (fun z : CoordinateSpace d ↦ ζ ‖z‖) (-h⁻¹ • x + h⁻¹ • y) :=
    funext fun y ↦ scaledKernel_sub_eq d ζ hh x y
  rw [heq]
  exact contDiff_const.mul (hζ_cd.comp (contDiff_const.add (contDiff_id.const_smul h⁻¹)))

private lemma integral_norm_iteratedFDeriv_scaledKernel_sub {ζ : ℝ → ℝ}
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖)) {h : ℝ} (hh : 0 < h)
    (x : CoordinateSpace d) {r : ℕ} (hr : r ≤ d) :
    ∫ y : CoordinateSpace d,
      ‖iteratedFDeriv ℝ r (fun w : CoordinateSpace d ↦ scaledKernel d ζ h (x - w)) y‖ =
      h⁻¹ ^ r * ∫ w : CoordinateSpace d,
        ‖iteratedFDeriv ℝ r (fun z : CoordinateSpace d ↦ ζ ‖z‖) w‖ := by
  let ζ_fn : CoordinateSpace d → ℝ := fun z ↦ ζ ‖z‖
  let g₀ : CoordinateSpace d → ℝ := fun z ↦ ζ_fn (-h⁻¹ • x + z)
  let g : CoordinateSpace d → ℝ := fun w ↦ g₀ (h⁻¹ • w)
  have hg_cd : ContDiff ℝ r g :=
    (hζ_cd.of_le (by exact_mod_cast hr)).comp
      (contDiff_const.add (contDiff_id.const_smul h⁻¹))
  have heq_fn : (fun w : CoordinateSpace d ↦ scaledKernel d ζ h (x - w)) =
      (h⁻¹ ^ d) • g := by
    ext w
    exact scaledKernel_sub_eq d ζ hh x w
  have hnorm : ∀ y : CoordinateSpace d,
      ‖iteratedFDeriv ℝ r (fun w : CoordinateSpace d ↦ scaledKernel d ζ h (x - w)) y‖ =
        (h⁻¹ ^ d * h⁻¹ ^ r) * ‖iteratedFDeriv ℝ r ζ_fn (-h⁻¹ • x + h⁻¹ • y)‖ := fun y ↦ by
    rw [heq_fn, iteratedFDeriv_const_smul_apply hg_cd.contDiffAt, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) d),
      TauCeti.norm_iteratedFDeriv_comp_const_smul g₀ h⁻¹ y r,
      Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
      show iteratedFDeriv ℝ r g₀ (h⁻¹ • y) = iteratedFDeriv ℝ r ζ_fn (-h⁻¹ • x + h⁻¹ • y) from
        iteratedFDeriv_comp_add_left r (-h⁻¹ • x) (h⁻¹ • y),
      mul_assoc]
  simp_rw [hnorm, MeasureTheory.integral_const_mul]
  have hint := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (CoordinateSpace d)))
    (fun z : CoordinateSpace d ↦ ‖iteratedFDeriv ℝ r ζ_fn (-h⁻¹ • x + z)‖) h⁻¹
    (hR := inv_nonneg.mpr hh.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv] at hint
  rw [hint, integral_add_left_eq_self (fun z ↦ ‖iteratedFDeriv ℝ r ζ_fn z‖) (-h⁻¹ • x),
    ← mul_assoc, mul_assoc (h⁻¹ ^ d) (h⁻¹ ^ r) (h ^ d), mul_comm (h⁻¹ ^ r) (h ^ d),
    ← mul_assoc (h⁻¹ ^ d) (h ^ d) (h⁻¹ ^ r), inv_pow, inv_mul_cancel₀ (pow_pos hh d).ne',
    one_mul]

private lemma omegaTube_subset_of_le {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') :
    omegaTube d ℓ ⊆ omegaTube d ℓ' := by
  intro p hp
  rw [mem_omegaTube_iff] at hp ⊢
  linarith

private lemma contDiffOn_charFlowJac {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {ℓ : ℝ} (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) :
    ContDiffOn ℝ d (fun z : CoordinateSpace d ↦ charFlowJac hd U a (splitCoord hd z))
      (coordEquiv hd '' omegaTube d ℓ) := by
  let e := coordEquiv hd
  let E_Ω : Set (CoordinateSpace d) := e '' omegaTube d ℓ
  have hEΩ_open : IsOpen E_Ω := e.toHomeomorph.isOpenMap _ (isOpen_omegaTube ℓ)
  have hψ_cd : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) (charFlowCoord hd U a) E_Ω := by
    have hflow := contDiffOn_charFlow hd hU ha
    have hmaps : MapsTo e.symm E_Ω (charDomain hd U a) := by
      rintro z ⟨p, hp, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hΩ hp
    refine (hflow.comp e.symm.contDiff.contDiffOn hmaps).congr fun z _ ↦ rfl
  have hf' : ContDiffOn ℝ (d : ℕ∞ω) (fderiv ℝ (charFlowCoord hd U a)) E_Ω :=
    hψ_cd.fderiv_of_isOpen hEΩ_open (by exact_mod_cast (le_rfl : (d : ℕ∞) + 1 ≤ (d : ℕ∞) + 1))
  have hdet : ContDiffOn ℝ d
      (fun z : CoordinateSpace d ↦ (fderiv ℝ (charFlowCoord hd U a) z).det) E_Ω :=
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ)
      (E := CoordinateSpace d) (r := d)).comp_contDiffOn hf'
  refine hdet.congr fun z _ ↦ ?_
  rw [charFlowJac_def, toCoord_splitCoord]

end QuadratureHelpers

/-! ### 2. Compact-Support Extension, Derivative Bounds, and Quadrature Error Theorem -/

section QuadratureErrorProof

variable {d : ℕ}

private def tubeIntegrand (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (v : CoordinateSpace d → ℝ)
    (ζ : ℝ → ℝ) (ℓ h : ℝ) (x z : CoordinateSpace d) : ℝ :=
  let _ := Classical.dec (splitCoord hd z ∈ omegaTube d ℓ)
  if splitCoord hd z ∈ omegaTube d ℓ then
    charFlowJac hd U a (splitCoord hd z) * v (charFlowCoord hd U a z) *
      scaledKernel d ζ h (x - charFlowCoord hd U a z)
  else 0

private lemma cthickening_subset_halfSpaceStrip (hd : 2 ≤ d) {X : Set (CoordinateSpace d)}
    (hX : IsCompact X) (hX_ne : X.Nonempty) (hX_pos : X ⊆ upperHalfSpace d)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.cthickening δ X ⊆ halfSpaceStrip d δ := by
  intro y hy
  rw [TauCeti.mem_cthickening_iff_infDist_le hX_ne hδ] at hy
  obtain ⟨x, hxX, hxy⟩ := hX.exists_infDist_eq_dist hX_ne y
  have hxy_le : dist y x ≤ δ := hxy ▸ hy
  rw [dist_eq_norm] at hxy_le
  have hfc : -δ ≤ firstCoord y - firstCoord x := by
    have h1 : |firstCoord (x - y)| ≤ ‖x - y‖ := by
      rw [firstCoord_apply hd]
      exact PiLp.norm_apply_le (x - y) ⟨0, by omega⟩
    have hsub : firstCoord (x - y) = firstCoord x - firstCoord y := by
      rw [firstCoord_apply hd, firstCoord_apply hd, firstCoord_apply hd, PiLp.sub_apply]
    rw [norm_sub_rev] at hxy_le
    rw [hsub] at h1
    exact (abs_le.mp ((abs_sub_comm (firstCoord x) (firstCoord y)).symm ▸ h1.trans hxy_le)).1
  have hx_pos := hX_pos hxX
  rw [mem_upperHalfSpace_iff] at hx_pos
  rw [mem_halfSpaceStrip_iff]
  linarith

private lemma support_tubeIntegrand_subset {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha1 : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ}
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {v : CoordinateSpace d → ℝ}
    {X : Set (CoordinateSpace d)} {x : CoordinateSpace d} (hx : x ∈ X)
    {h : ℝ} (hh : 0 < h) (hhδ : h ≤ δ) :
    let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
    Function.support (tubeIntegrand hd U a v ζ ℓ h x) ⊆
      coordEquiv hd '' (Φ_eph.symm '' Metric.cthickening δ X) := by
  classical
  intro Φ_eph z hz
  rw [Function.mem_support] at hz
  dsimp only [tubeIntegrand] at hz
  split_ifs at hz with hmem
  · have hker_ne : scaledKernel d ζ h (x - charFlowCoord hd U a z) ≠ 0 := fun hk ↦
      hz (by rw [hk, mul_zero])
    have hnorm : ‖x - charFlowCoord hd U a z‖ ≤ h := by
      by_contra hlt
      exact hker_ne (scaledKernel_eq_zero_of_lt_norm hζ hh (not_le.mp hlt))
    have hball : charFlowCoord hd U a z ∈ closedBall x h := by
      rwa [mem_closedBall_iff_norm, norm_sub_rev]
    have hct : charFlowCoord hd U a z ∈ Metric.cthickening δ X :=
      Metric.closedBall_subset_cthickening hx δ (closedBall_subset_closedBall hhδ hball)
    have hleft : Φ_eph.symm (charFlowCoord hd U a z) = splitCoord hd z := by
      change Φ_eph.symm (Φ_eph (splitCoord hd z)) = splitCoord hd z
      exact Φ_eph.left_inv hmem
    refine ⟨splitCoord hd z, ⟨charFlowCoord hd U a z, hct, hleft⟩, ?_⟩
    exact toCoord_splitCoord hd z
  · exact False.elim (hz rfl)

private lemma hasCompactSupport_tubeIntegrand {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha1 : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {v : CoordinateSpace d → ℝ}
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_ne : X.Nonempty)
    (hX_pos : X ⊆ upperHalfSpace d) {x : CoordinateSpace d} (hx : x ∈ X)
    {h : ℝ} (hh : 0 < h) (hhδ : h ≤ δ) :
    HasCompactSupport (tubeIntegrand hd U a v ζ ℓ h x) := by
  let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  have hKX_V : Metric.cthickening δ X ⊆ Φ_eph.target :=
    (cthickening_subset_halfSpaceStrip hd hX hX_ne hX_pos hδ.le).trans hstrip
  have hEQ_comp : IsCompact (coordEquiv hd '' (Φ_eph.symm '' Metric.cthickening δ X)) :=
    (hX.cthickening.image_of_continuousOn (Φ_eph.continuousOn_symm.mono hKX_V)).image
      (coordEquiv hd).continuous
  exact HasCompactSupport.of_support_subset_isCompact hEQ_comp
    (support_tubeIntegrand_subset hU ha1 hinc hΩ hζ hx hh hhδ)

private lemma contDiff_tubeIntegrand {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d}
    (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖))
    {v : CoordinateSpace d → ℝ} (hv : ContDiffOn ℝ d v (charFlow hd U a '' omegaTube d ℓ))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_ne : X.Nonempty)
    (hX_pos : X ⊆ upperHalfSpace d) {x : CoordinateSpace d} (hx : x ∈ X)
    {h : ℝ} (hh : 0 < h) (hhδ : h ≤ δ) :
    ContDiff ℝ d (tubeIntegrand hd U a v ζ ℓ h x) := by
  classical
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1))
  let e := coordEquiv hd
  let E_Ω : Set (CoordinateSpace d) := e '' omegaTube d ℓ
  have hEΩ_open : IsOpen E_Ω := e.toHomeomorph.isOpenMap _ (isOpen_omegaTube ℓ)
  let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  let E_Q : Set (CoordinateSpace d) := e '' (Φ_eph.symm '' Metric.cthickening δ X)
  have hKX_V : Metric.cthickening δ X ⊆ Φ_eph.target :=
    (cthickening_subset_halfSpaceStrip hd hX hX_ne hX_pos hδ.le).trans hstrip
  have hEQ_comp : IsCompact E_Q :=
    (hX.cthickening.image_of_continuousOn (Φ_eph.continuousOn_symm.mono hKX_V)).image e.continuous
  have hψ_cd : ContDiffOn ℝ d (charFlowCoord hd U a) E_Ω := by
    have hflow := (contDiffOn_charFlow hd hU ha).of_le
      (by exact_mod_cast (Nat.le_succ d) : (d : ℕ∞ω) ≤ (((d : ℕ∞) + 1 : ℕ∞) : ℕ∞ω))
    have hmaps : MapsTo e.symm E_Ω (charDomain hd U a) := by
      rintro z ⟨p, hp, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hΩ hp
    refine (hflow.comp e.symm.contDiff.contDiffOn hmaps).congr fun z _ ↦ rfl
  have hmaps_V : MapsTo (charFlowCoord hd U a) E_Ω (charFlow hd U a '' omegaTube d ℓ) := by
    rintro z ⟨p, hp, rfl⟩
    exact ⟨p, hp, (charFlowCoord_toCoord hd U a p.1 p.2).symm⟩
  have hF_EΩ : ContDiffOn ℝ d
      (fun z ↦ charFlowJac hd U a (splitCoord hd z) * v (charFlowCoord hd U a z) *
        scaledKernel d ζ h (x - charFlowCoord hd U a z)) E_Ω :=
    ((contDiffOn_charFlowJac hU ha hΩ).mul (hv.comp hψ_cd hmaps_V)).mul
      ((contDiff_scaledKernel_sub hζ_cd hh x).comp_contDiffOn hψ_cd)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ E_Ω
  · refine (hF_EΩ.contDiffAt (hEΩ_open.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hEΩ_open.mem_nhds hz] with w hw
    have hw' : splitCoord hd w ∈ omegaTube d ℓ := by
      rcases hw with ⟨p, hp, rfl⟩
      change splitCoord hd (toCoord hd p.1 p.2) ∈ omegaTube d ℓ
      rwa [splitCoord_toCoord hd]
    dsimp only [tubeIntegrand]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hw')
  · have hzQ : z ∉ E_Q := fun hmem ↦ hz (by
      rcases hmem with ⟨p, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨Φ_eph.symm y, Φ_eph.map_target (hKX_V hy), rfl⟩)
    refine (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hEQ_comp.isClosed.isOpen_compl.mem_nhds hzQ] with w hw
    by_contra hne
    exact hw (support_tubeIntegrand_subset hU ha1 hinc hΩ hζ hx hh hhδ
      (Function.mem_support.mpr hne))

private lemma integral_tubeIntegrand_eq_kernelConv {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d}
    (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖))
    {v : CoordinateSpace d → ℝ} (hv : ContDiffOn ℝ d v (charFlow hd U a '' omegaTube d ℓ))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_ne : X.Nonempty)
    (hX_pos : X ⊆ upperHalfSpace d) {x : CoordinateSpace d} (hx : x ∈ X)
    {h : ℝ} (hh : 0 < h) (hhδ : h ≤ δ) :
    ∫ z : CoordinateSpace d, tubeIntegrand hd U a v ζ ℓ h x z = kernelConv d ζ h v x := by
  classical
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1))
  have ha2 : ContDiffOn ℝ 2 a U :=
    ha.of_le ((by exact_mod_cast hd : ((2 : ℕ) : ℕ∞ω) ≤ d).trans
      (by exact_mod_cast (Nat.le_succ d) : (d : ℕ∞ω) ≤ (((d : ℕ∞) + 1 : ℕ∞) : ℕ∞ω)))
  let e := coordEquiv hd
  have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_coordEquiv hd
  have hF_cd := contDiff_tubeIntegrand hU ha hinc hδ hΩ hstrip hζ hζ_cd hv hX hX_ne hX_pos hx hh hhδ
  have hF_supp := hasCompactSupport_tubeIntegrand hU ha1 hinc hδ hΩ hstrip hζ (v := v) hX hX_ne
    hX_pos hx hh hhδ
  have hint_prod : Integrable (fun p : ℝ × CoordinateSpace (d - 1) ↦
      tubeIntegrand hd U a v ζ ℓ h x (e p)) :=
    (hF_cd.continuous.comp e.continuous).integrable_of_hasCompactSupport
      (hF_supp.comp_homeomorph e.toHomeomorph)
  have hint_tube : IntegrableOn (fun p : ℝ × CoordinateSpace (d - 1) ↦
      charFlowJac hd U a p * v (charFlow hd U a p) * scaledKernel d ζ h (x - charFlow hd U a p))
      (omegaTube d ℓ) := by
    refine hint_prod.integrableOn.congr_fun (fun p hp ↦ ?_)
      (measurableSet_Ioi.prod MeasurableSet.univ)
    dsimp only [tubeIntegrand]
    have heq : splitCoord hd (e p) = p := splitCoord_toCoord hd p.1 p.2
    have hfl : charFlowCoord hd U a (e p) = charFlow hd U a p :=
      charFlowCoord_toCoord hd U a p.1 p.2
    rw [heq, hfl]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hp)
  have h1 : ∫ z : CoordinateSpace d, tubeIntegrand hd U a v ζ ℓ h x z =
      ∫ p : ℝ × CoordinateSpace (d - 1), tubeIntegrand hd U a v ζ ℓ h x (e p) :=
    (hmp.integral_comp' (tubeIntegrand hd U a v ζ ℓ h x)).symm
  have h2 : ∫ p : ℝ × CoordinateSpace (d - 1), tubeIntegrand hd U a v ζ ℓ h x (e p) =
      ∫ p in omegaTube d ℓ, charFlowJac hd U a p * v (charFlow hd U a p) *
        scaledKernel d ζ h (x - charFlow hd U a p) := by
    have hcongr : ∫ p in omegaTube d ℓ, charFlowJac hd U a p * v (charFlow hd U a p) *
          scaledKernel d ζ h (x - charFlow hd U a p) =
        ∫ p in omegaTube d ℓ, tubeIntegrand hd U a v ζ ℓ h x (e p) := by
      refine MeasureTheory.setIntegral_congr_fun
        (by rw [omegaTube_def]; exact measurableSet_Ioi.prod MeasurableSet.univ) fun p hp ↦ ?_
      dsimp only [tubeIntegrand]
      have heq : splitCoord hd (e p) = p := splitCoord_toCoord hd p.1 p.2
      have hfl : charFlowCoord hd U a (e p) = charFlow hd U a p :=
        charFlowCoord_toCoord hd U a p.1 p.2
      rw [heq, hfl]
      exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hp)).symm
    rw [hcongr]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    dsimp only [tubeIntegrand]
    have heq : splitCoord hd (e p) = p := splitCoord_toCoord hd p.1 p.2
    rw [heq]
    exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hp hmem)
  rw [h1, h2, omegaTube_def, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (by simpa only [← omegaTube_def,
      ← MeasureTheory.Measure.volume_eq_prod] using hint_tube)]
  simp_rw [MeasureTheory.setIntegral_univ]
  exact (kernelConv_eq_omegaTube_integral_le hU ha2 hinc hΩ hstrip hζ
    (continuousOn_radial_of_contDiff hd hζ_cd) hv.continuousOn hh hhδ (hX_pos hx)).symm

private lemma tsum_scaled_tubeIntegrand_eq_discrApprox {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha1 : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ ℓ' δ : ℝ} (hℓ' : ℓ < ℓ') (hδ : 0 < δ)
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {v : CoordinateSpace d → ℝ}
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_ne : X.Nonempty)
    (hX_pos : X ⊆ upperHalfSpace d) {x : CoordinateSpace d} (hx : x ∈ X)
    {h ε Δs : ℝ} (hh : 0 < h) (hhδ : h ≤ δ) (hε : 0 < ε) (hΔs : 0 < Δs) :
    let hc : Δs / ε ≠ 0 := (div_pos hΔs hε).ne'
    let G : CoordinateSpace d → ℝ := fun p ↦
      (Δs / ε) * tubeIntegrand hd U a v ζ ℓ h x (firstCoordScaleEquiv hd hc p)
    ∑' k : Fin d → ℤ, ε ^ d * G (0 + Quadrature.latticePoint d ε k) =
      discrApprox hd U a v ζ ℓ h ε Δs x := by
  classical
  intro hc G
  have hΩ : omegaTube d ℓ ⊆ charDomain hd U a := (omegaTube_subset_of_le hℓ'.le).trans hΩ'
  have hF_supp := hasCompactSupport_tubeIntegrand hU ha1 hinc hδ hΩ hstrip hζ (v := v)
    hX hX_ne hX_pos hx hh hhδ
  have hG_supp : HasCompactSupport G :=
    (hF_supp.comp_homeomorph (firstCoordScaleEquiv hd hc).toHomeomorph).mul_left
  have hsumm : Summable fun k : Fin d → ℤ ↦
      ε ^ d * G (0 + Quadrature.latticePoint d ε k) := by
    simpa only [zero_add] using (Quadrature.summable_latticePoint_of_hasCompactSupport hε
      hG_supp 0).mul_left (ε ^ d)
  have hsumm_prod : Summable fun q : ℤ × (Fin (d - 1) → ℤ) ↦
      ε ^ d * G (0 + Quadrature.latticePoint d ε (latticeEquiv hd q)) :=
    hsumm.comp_injective (latticeEquiv hd).injective
  rw [← (latticeEquiv hd).tsum_eq,
    hsumm_prod.tsum_prod' fun j ↦ hsumm_prod.comp_injective (Prod.mk_right_injective j),
    discrApprox_def]
  refine tsum_congr fun j ↦ ?_
  have heps : ε ^ d * (Δs / ε) = Δs * ε ^ (d - 1) := by
    calc ε ^ d * (Δs / ε) = ε ^ ((d - 1) + 1) * (Δs / ε) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (ε ^ (d - 1) * ε) * (Δs / ε) := by rw [pow_succ]
      _ = Δs * ε ^ (d - 1) := by field_simp [hε.ne']
  have hpt : ∀ m : Fin (d - 1) → ℤ,
      ε ^ d * G (0 + Quadrature.latticePoint d ε (latticeEquiv hd (j, m))) =
        (Δs * ε ^ (d - 1)) * tubeIntegrand hd U a v ζ ℓ h x
          (toCoord hd (gridTime Δs j) (transverseNode d ε m)) := fun m ↦ by
    dsimp only [G]
    rw [zero_add, firstCoordScaleEquiv_apply, firstCoord_latticePoint_latticeEquiv,
      tailCoord_latticePoint_latticeEquiv, ← mul_assoc, heps, gridTime_apply]
    congr 2
    field_simp [hε.ne']
  simp_rw [hpt]
  split_ifs with hj
  · refine tsum_congr fun m ↦ ?_
    have hs_ge : -ℓ ≤ gridTime Δs j := by
      have h1 := gridTime_lowerTimeIndex_ge (ℓ := ℓ) hΔs
      have h2 : gridTime Δs (lowerTimeIndex ℓ Δs) ≤ gridTime Δs j := by
        simp only [gridTime_apply]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔs.le
      exact h1.trans h2
    rcases lt_or_eq_of_le hs_ge with hs_lt | hs_eq
    · have hmem : splitCoord hd (toCoord hd (gridTime Δs j) (transverseNode d ε m)) ∈
          omegaTube d ℓ := by
        rw [splitCoord_toCoord hd, mem_omegaTube_iff]
        exact hs_lt
      dsimp only [tubeIntegrand]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hmem)]
      rw [splitCoord_toCoord hd, charFlowCoord_toCoord, scaledPartRho_apply, partRho_def,
        partWeight_def, partVal_def, partPos_def]
      ring
    · have hnot : splitCoord hd (toCoord hd (gridTime Δs j) (transverseNode d ε m)) ∉
          omegaTube d ℓ := by
        rw [splitCoord_toCoord hd, mem_omegaTube_iff, ← hs_eq]
        exact lt_irrefl (-ℓ)
      dsimp only [tubeIntegrand]
      rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hnot hmem), mul_zero]
      have hker_zero : scaledKernel d ζ h (x - partPos hd U a ε m (gridTime Δs j)) = 0 := by
        refine scaledKernel_eq_zero_of_lt_norm hζ hh ?_
        rw [← norm_sub_rev, ← not_le, ← mem_closedBall_iff_norm]
        intro hmem_ball
        have hmem_V : partPos hd U a ε m (gridTime Δs j) ∈ charFlow hd U a '' omegaTube d ℓ :=
          hstrip (closedBall_subset_halfSpaceStrip_of_le hd (hX_pos hx) hhδ hmem_ball)
        rcases hmem_V with ⟨p, hp, hp_eq⟩
        rw [partPos_def] at hp_eq
        have hp_dom : p ∈ charDomain hd U a := hΩ hp
        have hq_dom : (gridTime Δs j, transverseNode d ε m) ∈ charDomain hd U a := by
          refine hΩ' ?_
          rw [mem_omegaTube_iff, ← hs_eq]
          linarith
        have heq_pt := injOn_charFlow hU ha1 hinc hp_dom hq_dom hp_eq
        rw [heq_pt, mem_omegaTube_iff, ← hs_eq] at hp
        exact lt_irrefl (-ℓ) hp
      rw [hker_zero, mul_zero]
  · have hj_lt : j < lowerTimeIndex ℓ Δs := not_le.mp hj
    have hs_lt : gridTime Δs j < -ℓ := gridTime_lt_neg_of_lt_lowerTimeIndex hΔs hj_lt
    have hzero : (fun m : Fin (d - 1) → ℤ ↦
        (Δs * ε ^ (d - 1)) * tubeIntegrand hd U a v ζ ℓ h x
          (toCoord hd (gridTime Δs j) (transverseNode d ε m))) = 0 := by
      ext m
      have hnot : splitCoord hd (toCoord hd (gridTime Δs j) (transverseNode d ε m)) ∉
          omegaTube d ℓ := by
        rw [splitCoord_toCoord hd, mem_omegaTube_iff]
        exact hs_lt.not_gt
      dsimp only [tubeIntegrand]
      rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hnot hmem), mul_zero]
      rfl
    rw [hzero, Pi.zero_def, tsum_zero]

private lemma integrableOn_finset_sum_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun z ↦ ∑ i ∈ I, f i z) s μ ∧
      ∫ z in s, (∑ i ∈ I, f i z) ∂μ = ∑ i ∈ I, ∫ z in s, f i z ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨MeasureTheory.integrableOn_zero, MeasureTheory.integral_zero α ℝ⟩
  | @insert a I ha_not ih =>
      have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a I)
      have hI_int : ∀ i ∈ I, IntegrableOn (f i) s μ :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      obtain ⟨hsum_int, hsum_eq⟩ := ih hI_int
      have hfun : (fun z ↦ ∑ i ∈ insert a I, f i z) = fun z ↦ f a z + ∑ i ∈ I, f i z := by
        ext z; rw [Finset.sum_insert ha_not]
      rw [hfun]
      refine ⟨ha_int.add hsum_int, ?_⟩
      rw [MeasureTheory.integral_add ha_int hsum_int, hsum_eq, Finset.sum_insert ha_not]

private lemma exists_tubeIntegrand_deriv_bound {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d}
    (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖))
    {v : CoordinateSpace d → ℝ} (hv : ContDiffOn ℝ d v (charFlow hd U a '' omegaTube d ℓ))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_ne : X.Nonempty)
    (hX_pos : X ⊆ upperHalfSpace d) :
    ∃ C_F ≥ 0, ∀ x ∈ X, ∀ {h : ℝ}, 0 < h → h ≤ δ →
      ∫ z : CoordinateSpace d,
        ‖iteratedFDeriv ℝ d (tubeIntegrand hd U a v ζ ℓ h x) z‖ ≤ C_F * h⁻¹ ^ d := by
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1))
  have ha2 : ContDiffOn ℝ 2 a U :=
    ha.of_le ((by exact_mod_cast hd : ((2 : ℕ) : ℕ∞ω) ≤ d).trans
      (by exact_mod_cast (Nat.le_succ d) : (d : ℕ∞ω) ≤ (((d : ℕ∞) + 1 : ℕ∞) : ℕ∞ω)))
  let e := coordEquiv hd
  let E_Ω : Set (CoordinateSpace d) := e '' omegaTube d ℓ
  have hEΩ_open : IsOpen E_Ω := e.toHomeomorph.isOpenMap _ (isOpen_omegaTube ℓ)
  let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  let Q_X : Set (ℝ × CoordinateSpace (d - 1)) := Φ_eph.symm '' Metric.cthickening δ X
  let E_Q : Set (CoordinateSpace d) := e '' Q_X
  have hKX_V : Metric.cthickening δ X ⊆ Φ_eph.target :=
    (cthickening_subset_halfSpaceStrip hd hX hX_ne hX_pos hδ.le).trans hstrip
  have hQX_comp : IsCompact Q_X :=
    hX.cthickening.image_of_continuousOn (Φ_eph.continuousOn_symm.mono hKX_V)
  have hQX_sub : Q_X ⊆ omegaTube d ℓ := by
    rintro p ⟨y, hy, rfl⟩
    exact Φ_eph.map_target (hKX_V hy)
  have hQX_ne : Q_X.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    exact ⟨Φ_eph.symm x₀, x₀, Metric.self_subset_cthickening X hx₀, rfl⟩
  have hEQ_comp : IsCompact E_Q := hQX_comp.image e.continuous
  have hEQ_sub : E_Q ⊆ E_Ω := image_mono hQX_sub
  let ψ : CoordinateSpace d → CoordinateSpace d := charFlowCoord hd U a
  have hψ_cd : ContDiffOn ℝ d ψ E_Ω := by
    have hflow := (contDiffOn_charFlow hd hU ha).of_le
      (by exact_mod_cast (Nat.le_succ d) : (d : ℕ∞ω) ≤ (((d : ℕ∞) + 1 : ℕ∞) : ℕ∞ω))
    have hmaps : MapsTo e.symm E_Ω (charDomain hd U a) := by
      rintro z ⟨p, hp, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hΩ hp
    refine (hflow.comp e.symm.contDiff.contDiffOn hmaps).congr fun z _ ↦ rfl
  have hmaps_V : MapsTo ψ E_Ω (charFlow hd U a '' omegaTube d ℓ) := by
    rintro z ⟨p, hp, rfl⟩
    exact ⟨p, hp, (charFlowCoord_toCoord hd U a p.1 p.2).symm⟩
  let u_nat : CoordinateSpace d → ℝ :=
    fun z ↦ charFlowJac hd U a (splitCoord hd z) * v (ψ z)
  have hu_cd : ContDiffOn ℝ d u_nat E_Ω :=
    (contDiffOn_charFlowJac hU ha hΩ).mul (hv.comp hψ_cd hmaps_V)
  obtain ⟨C_u, hCu0, hCu⟩ :=
    hu_cd.exists_nonneg_bound_iteratedFDeriv_of_isOpen hEΩ_open hEQ_comp hEQ_sub
  obtain ⟨D₀, _, hD₀⟩ :=
    hψ_cd.exists_nonneg_bound_iteratedFDeriv_of_isOpen hEΩ_open hEQ_comp hEQ_sub
  let D : ℝ := max 1 D₀
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_pow : ∀ i, 1 ≤ i → i ≤ d → ∀ z ∈ E_Q, ‖iteratedFDeriv ℝ i ψ z‖ ≤ D ^ i := by
    intro i hi1 hid z hz
    exact ((hD₀ i hid z hz).trans (le_max_right _ _)).trans (le_self_pow₀ hD1 (by omega))
  have hjac_cont : ContinuousOn (charFlowJac hd U a) Q_X := by
    refine (((contDiffOn_charFlowJac hU ha hΩ).continuousOn.comp e.continuous.continuousOn
      (mapsTo_image e (omegaTube d ℓ))).mono hQX_sub).congr fun p _ ↦ ?_
    dsimp only [Function.comp_apply, e]
    rw [← toCoord_def hd p.1 p.2, splitCoord_toCoord hd]
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hQX_comp.exists_isMinOn hQX_ne hjac_cont
  let J_min : ℝ := charFlowJac hd U a p₀
  have hJmin_pos : 0 < J_min := charFlowJac_pos hU ha2 hinc (hΩ (hQX_sub hp₀))
  let ζ_fn : CoordinateSpace d → ℝ := fun z ↦ ζ ‖z‖
  let I_ζ : ℝ := ∑ r ∈ Finset.range (d + 1), ∫ w : CoordinateSpace d, ‖iteratedFDeriv ℝ r ζ_fn w‖
  have hIζ_nn : 0 ≤ I_ζ :=
    Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  let M_δ : ℝ := max 1 δ
  have hMδ1 : 1 ≤ M_δ := le_max_left _ _
  let C_comp : ℝ := (2 : ℝ) ^ d * C_u * (d ! : ℝ) * D ^ d
  have hCcomp_nn : 0 ≤ C_comp := by positivity
  refine ⟨C_comp * J_min⁻¹ * M_δ ^ d * I_ζ, by positivity, fun x hx h hh hhδ ↦ ?_⟩
  let F_x := tubeIntegrand hd U a v ζ ℓ h x
  let k_xh : CoordinateSpace d → ℝ := fun y ↦ scaledKernel d ζ h (x - y)
  have hk_cd : ContDiff ℝ d k_xh := contDiff_scaledKernel_sub hζ_cd hh x
  have hF_supp := hasCompactSupport_tubeIntegrand hU ha1 hinc hδ hΩ hstrip hζ (v := v)
    hX hX_ne hX_pos hx hh hhδ
  have hkψ_cd : ContDiffOn ℝ d (k_xh ∘ ψ) E_Ω := hk_cd.comp_contDiffOn hψ_cd
  have hsupp_deriv : ∀ z ∉ E_Q, ‖iteratedFDeriv ℝ d F_x z‖ = 0 := fun z hz ↦ by
    have hev : F_x =ᶠ[𝓝 z] 0 := by
      filter_upwards [hEQ_comp.isClosed.isOpen_compl.mem_nhds hz] with w hw
      by_contra hne
      exact hw (support_tubeIntegrand_subset hU ha1 hinc hΩ hζ hx hh hhδ
        (Function.mem_support.mpr hne))
    rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds,
      show (0 : CoordinateSpace d → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
      iteratedFDeriv_const_of_ne (by omega : d ≠ 0), Pi.zero_apply, norm_zero]
  have hint_eq : ∫ z : CoordinateSpace d, ‖iteratedFDeriv ℝ d F_x z‖ =
      ∫ z in E_Q, ‖iteratedFDeriv ℝ d F_x z‖ :=
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_deriv).symm
  have hpt : ∀ z ∈ E_Q, ‖iteratedFDeriv ℝ d F_x z‖ ≤
      C_comp * ∑ r ∈ Finset.range (d + 1), ‖iteratedFDeriv ℝ r k_xh (ψ z)‖ := by
    classical
    intro z hz
    have hzΩ : z ∈ E_Ω := hEQ_sub hz
    have hev : F_x =ᶠ[𝓝 z] fun w ↦ u_nat w * (k_xh ∘ ψ) w := by
      filter_upwards [hEΩ_open.mem_nhds hzΩ] with w hw
      have hw' : splitCoord hd w ∈ omegaTube d ℓ := by
        rcases hw with ⟨p, hp, rfl⟩
        change splitCoord hd (toCoord hd p.1 p.2) ∈ omegaTube d ℓ
        rwa [splitCoord_toCoord hd]
      dsimp only [F_x, tubeIntegrand, u_nat, k_xh, ψ]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hw')]
      rfl
    rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen d hEΩ_open hzΩ]
    have hmul := norm_iteratedFDerivWithin_mul_le hu_cd hkψ_cd hEΩ_open.uniqueDiffOn hzΩ
      (le_refl (d : ℕ∞ω))
    let S_k : ℝ := ∑ r ∈ Finset.range (d + 1), ‖iteratedFDeriv ℝ r k_xh (ψ z)‖
    have hSk_nn : 0 ≤ S_k := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (d.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i u_nat E_Ω z‖ *
          ‖iteratedFDerivWithin ℝ (d - i) (k_xh ∘ ψ) E_Ω z‖ ≤
          (d.choose i : ℝ) * C_u * ((d ! : ℝ) * S_k * D ^ d) := fun i hi ↦ by
      have hid : i ≤ d := Finset.mem_range_succ_iff.mp hi
      rw [iteratedFDerivWithin_of_isOpen i hEΩ_open hzΩ,
        iteratedFDerivWithin_of_isOpen (d - i) hEΩ_open hzΩ]
      have hcomp := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
        ((hk_cd.of_le (by exact_mod_cast Nat.sub_le d i)).contDiffAt)
        ((hψ_cd.of_le (by exact_mod_cast Nat.sub_le d i)).contDiffAt (hEΩ_open.mem_nhds hzΩ))
        (fun j hj ↦ Finset.single_le_sum (f := fun r ↦ ‖iteratedFDeriv ℝ r k_xh (ψ z)‖)
          (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range_succ_iff.mpr (hj.trans (Nat.sub_le d i))))
        (fun j hj1 hj ↦ hD_pow j hj1 (hj.trans (Nat.sub_le d i)) z hz)
      have hfac : ((d - i)! : ℝ) * S_k * D ^ (d - i) ≤ (d ! : ℝ) * S_k * D ^ d := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le (Nat.sub_le d i)) hSk_nn)
          (pow_le_pow_right₀ hD1 (Nat.sub_le d i)) (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCu i hid z hz) (by positivity))
        (hcomp.trans hfac) (norm_nonneg _) (by positivity)
    calc ‖iteratedFDerivWithin ℝ d (fun w ↦ u_nat w * (k_xh ∘ ψ) w) E_Ω z‖
        ≤ ∑ i ∈ Finset.range (d + 1),
            (d.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i u_nat E_Ω z‖ *
              ‖iteratedFDerivWithin ℝ (d - i) (k_xh ∘ ψ) E_Ω z‖ := hmul
      _ ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * C_u * ((d ! : ℝ) * S_k * D ^ d) :=
            Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) * (C_u * ((d ! : ℝ) * S_k * D ^ d)) := by
            simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = C_comp * S_k := by
            have hbin : (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) = (2 : ℝ) ^ d := by
              exact_mod_cast Nat.sum_range_choose d
            rw [hbin]
            dsimp only [C_comp]
            ring
  have hF_cd := contDiff_tubeIntegrand hU ha hinc hδ hΩ hstrip hζ hζ_cd hv hX hX_ne hX_pos hx hh hhδ
  have hint_F_EQ : IntegrableOn (fun z ↦ ‖iteratedFDeriv ℝ d F_x z‖) E_Q :=
    ((hF_cd.continuous_iteratedFDeriv le_rfl).norm).continuousOn.integrableOn_compact hEQ_comp
  have hint_sum_EQ : ∀ r ∈ Finset.range (d + 1),
      IntegrableOn (fun z ↦ ‖iteratedFDeriv ℝ r k_xh (ψ z)‖) E_Q := fun r hr ↦
    (((hk_cd.of_le (by exact_mod_cast Finset.mem_range_succ_iff.mp hr)).continuous_iteratedFDeriv
      le_rfl).norm.continuousOn.comp hψ_cd.continuousOn hmaps_V).mono hEQ_sub
      |>.integrableOn_compact hEQ_comp
  have hstep1 : ∫ z in E_Q, ‖iteratedFDeriv ℝ d F_x z‖ ≤
      C_comp * ∑ r ∈ Finset.range (d + 1), ∫ z in E_Q, ‖iteratedFDeriv ℝ r k_xh (ψ z)‖ := by
    obtain ⟨hsum_int0, hsum_eq⟩ := integrableOn_finset_sum_mem (Finset.range (d + 1))
      (fun r z ↦ ‖iteratedFDeriv ℝ r k_xh (ψ z)‖) hint_sum_EQ
    have hsum_int : IntegrableOn
        (fun z ↦ C_comp * ∑ r ∈ Finset.range (d + 1), ‖iteratedFDeriv ℝ r k_xh (ψ z)‖) E_Q :=
      hsum_int0.const_mul C_comp
    calc ∫ z in E_Q, ‖iteratedFDeriv ℝ d F_x z‖
        ≤ ∫ z in E_Q, C_comp * ∑ r ∈ Finset.range (d + 1), ‖iteratedFDeriv ℝ r k_xh (ψ z)‖ :=
          MeasureTheory.setIntegral_mono_on hint_F_EQ hsum_int hEQ_comp.measurableSet hpt
      _ = C_comp * ∫ z in E_Q, ∑ r ∈ Finset.range (d + 1), ‖iteratedFDeriv ℝ r k_xh (ψ z)‖ :=
          MeasureTheory.integral_const_mul _ _
      _ = C_comp * ∑ r ∈ Finset.range (d + 1), ∫ z in E_Q, ‖iteratedFDeriv ℝ r k_xh (ψ z)‖ := by
          rw [hsum_eq]
  have hterm_r : ∀ r ∈ Finset.range (d + 1),
      ∫ z in E_Q, ‖iteratedFDeriv ℝ r k_xh (ψ z)‖ ≤
        J_min⁻¹ * M_δ ^ d * h⁻¹ ^ d * ∫ w : CoordinateSpace d, ‖iteratedFDeriv ℝ r ζ_fn w‖ := by
    intro r hr
    have hrd : r ≤ d := Finset.mem_range_succ_iff.mp hr
    have hmp := measurePreserving_coordEquiv hd
    have hpre : e ⁻¹' E_Q = Q_X := e.injective.preimage_image Q_X
    have h1 := hmp.setIntegral_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z ↦ ‖iteratedFDeriv ℝ r k_xh (ψ z)‖) E_Q
    rw [hpre] at h1
    have h2 : ∫ z in E_Q, ‖iteratedFDeriv ℝ r k_xh (ψ z)‖ =
        ∫ p in Q_X, ‖iteratedFDeriv ℝ r k_xh (charFlow hd U a p)‖ := by
      rw [← h1]
      refine MeasureTheory.setIntegral_congr_fun hQX_comp.measurableSet fun p _ ↦ ?_
      change ‖iteratedFDeriv ℝ r k_xh (charFlowCoord hd U a (toCoord hd p.1 p.2))‖ = _
      rw [charFlowCoord_toCoord]
    have hjac_inv : ∀ p ∈ Q_X, ‖iteratedFDeriv ℝ r k_xh (charFlow hd U a p)‖ ≤
        J_min⁻¹ * (charFlowJac hd U a p * ‖iteratedFDeriv ℝ r k_xh (charFlow hd U a p)‖) := by
      intro p hp
      have hjmin : J_min ≤ charFlowJac hd U a p := hp₀_min hp
      rw [← mul_assoc, mul_comm J_min⁻¹ (charFlowJac hd U a p)]
      have hge1 : 1 ≤ charFlowJac hd U a p * J_min⁻¹ :=
        (le_div_iff₀ hJmin_pos).mpr (by simpa using hjmin)
      exact le_mul_of_one_le_left (norm_nonneg _) hge1
    have hk_r_cont : Continuous (fun y : CoordinateSpace d ↦ ‖iteratedFDeriv ℝ r k_xh y‖) :=
      ((hk_cd.of_le (by exact_mod_cast hrd)).continuous_iteratedFDeriv le_rfl).norm
    have hk_r_supp : HasCompactSupport (fun y : CoordinateSpace d ↦ ‖iteratedFDeriv ℝ r k_xh y‖) :=
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x h) fun y hy ↦ by
        rw [Function.mem_support] at hy
        by_contra hnot
        have hev : k_xh =ᶠ[𝓝 y] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
          rw [mem_compl_iff, mem_closedBall_iff_norm, not_le, norm_sub_rev] at hw
          exact scaledKernel_eq_zero_of_lt_norm hζ hh hw
        exact hy (by
          rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds]
          rcases eq_or_ne r 0 with rfl | hr0
          · rw [norm_iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
          · rw [show (0 : CoordinateSpace d → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
              iteratedFDeriv_const_of_ne hr0, Pi.zero_apply, norm_zero])).mono
        subset_rfl
    have hk_r_int : Integrable (fun y : CoordinateSpace d ↦ ‖iteratedFDeriv ℝ r k_xh y‖) :=
      hk_r_cont.integrable_of_hasCompactSupport hk_r_supp
    have hflow_cont : ContinuousOn (charFlow hd U a) Q_X :=
      (contDiffOn_charFlow hd hU
        (by simpa using ha1 : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U)).continuousOn.mono
        (hQX_sub.trans hΩ)
    have hQX_int1 : IntegrableOn (fun p ↦ ‖iteratedFDeriv ℝ r k_xh (charFlow hd U a p)‖) Q_X :=
      (hk_r_cont.comp_continuousOn hflow_cont).integrableOn_compact hQX_comp
    have hQX_int2 : IntegrableOn
        (fun p ↦ J_min⁻¹ * (charFlowJac hd U a p * ‖iteratedFDeriv ℝ r k_xh (charFlow hd U a p)‖))
        Q_X :=
      ((hjac_cont.mul (hk_r_cont.comp_continuousOn hflow_cont)).integrableOn_compact
        hQX_comp).const_mul J_min⁻¹
    have hcov := integral_charDomain_eq hU ha2 hinc hQX_comp.measurableSet (hQX_sub.trans hΩ)
      (fun y ↦ ‖iteratedFDeriv ℝ r k_xh y‖)
    simp only [smul_eq_mul] at hcov
    have hh_pow : h⁻¹ ^ r ≤ M_δ ^ d * h⁻¹ ^ d := by
      have hdr : h ^ (d - r) ≤ M_δ ^ d :=
        (pow_le_pow_left₀ hh.le (hhδ.trans (le_max_right 1 δ)) (d - r)).trans
          (pow_le_pow_right₀ hMδ1 (Nat.sub_le d r))
      have heq_pow : h⁻¹ ^ r = h ^ (d - r) * h⁻¹ ^ d := by
        rw [inv_pow, inv_pow]
        field_simp [hh.ne']
        rw [← pow_add, Nat.add_sub_cancel' hrd]
      rw [heq_pow]
      exact mul_le_mul_of_nonneg_right hdr (pow_nonneg (inv_nonneg.mpr hh.le) d)
    calc ∫ z in E_Q, ‖iteratedFDeriv ℝ r k_xh (ψ z)‖
        = ∫ p in Q_X, ‖iteratedFDeriv ℝ r k_xh (charFlow hd U a p)‖ := h2
      _ ≤ ∫ p in Q_X, J_min⁻¹ *
            (charFlowJac hd U a p * ‖iteratedFDeriv ℝ r k_xh (charFlow hd U a p)‖) :=
          MeasureTheory.setIntegral_mono_on hQX_int1 hQX_int2 hQX_comp.measurableSet hjac_inv
      _ = J_min⁻¹ * ∫ p in Q_X,
            charFlowJac hd U a p * ‖iteratedFDeriv ℝ r k_xh (charFlow hd U a p)‖ :=
          MeasureTheory.integral_const_mul _ _
      _ = J_min⁻¹ * ∫ y in charFlow hd U a '' Q_X, ‖iteratedFDeriv ℝ r k_xh y‖ := by
          rw [← hcov]
      _ ≤ J_min⁻¹ * ∫ y : CoordinateSpace d, ‖iteratedFDeriv ℝ r k_xh y‖ :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_le_integral hk_r_int (ae_of_all _ fun _ ↦ norm_nonneg _))
            (inv_nonneg.mpr hJmin_pos.le)
      _ = J_min⁻¹ * (h⁻¹ ^ r * ∫ w : CoordinateSpace d, ‖iteratedFDeriv ℝ r ζ_fn w‖) := by
          rw [integral_norm_iteratedFDeriv_scaledKernel_sub hζ_cd hh x hrd]
      _ ≤ J_min⁻¹ * ((M_δ ^ d * h⁻¹ ^ d) * ∫ w : CoordinateSpace d, ‖iteratedFDeriv ℝ r ζ_fn w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hh_pow
              (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _))
            (inv_nonneg.mpr hJmin_pos.le)
      _ = J_min⁻¹ * M_δ ^ d * h⁻¹ ^ d * ∫ w : CoordinateSpace d, ‖iteratedFDeriv ℝ r ζ_fn w‖ := by
          ring
  rw [hint_eq]
  calc ∫ z in E_Q, ‖iteratedFDeriv ℝ d F_x z‖
      ≤ C_comp * ∑ r ∈ Finset.range (d + 1), ∫ z in E_Q, ‖iteratedFDeriv ℝ r k_xh (ψ z)‖ := hstep1
    _ ≤ C_comp * ∑ r ∈ Finset.range (d + 1),
          (J_min⁻¹ * M_δ ^ d * h⁻¹ ^ d * ∫ w : CoordinateSpace d, ‖iteratedFDeriv ℝ r ζ_fn w‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_r) hCcomp_nn
    _ = (C_comp * J_min⁻¹ * M_δ ^ d * I_ζ) * h⁻¹ ^ d := by
          rw [← Finset.mul_sum]
          dsimp only [I_ζ]
          ring

/-- **Uniform Raviart quadrature error estimate along characteristics `(eq_bound_Dx)`**
(Section 3.4): for any `v ∈ C^d(Φ(Ω_ℓ))`, compact `X ⊂ ℝ^d_+`, `0 < ℓ < ℓ'`, `δ > 0`, and
`A > 0` with `Ω_{ℓ'} ⊆ Ω` and `U_δ ⊆ Φ(Ω_ℓ)`, there exists `C > 0` depending only on `d`, `a`,
`v`, `ζ`, `ℓ`, `δ`, `X`, and `A` such that for all `x ∈ X`, `0 < h ≤ δ`, `0 < ε`, and
`0 < Δs ≤ A ε`,
`|(v * ζ^h)(x) - Π_h^{ε,Δs}(v)(x)| ≤ C (ε / h)^d`. -/
theorem exists_quadrature_err_on_compact {d : ℕ} {hd : 2 ≤ d}
    {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {ℓ ℓ' δ : ℝ} (hℓ' : ℓ < ℓ') (hδ : 0 < δ)
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖))
    {v : CoordinateSpace d → ℝ} (hv : ContDiffOn ℝ d v (charFlow hd U a '' omegaTube d ℓ))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace d)
    {A : ℝ} (hA : 0 < A) :
    ∃ C > 0, ∀ x ∈ X, ∀ {h ε Δs : ℝ},
      0 < h → h ≤ δ → 0 < ε → 0 < Δs → Δs ≤ A * ε →
      |kernelConv d ζ h v x - discrApprox hd U a v ζ ℓ h ε Δs x| ≤ C * (ε / h) ^ d := by
  rcases eq_empty_or_nonempty X with rfl | hX_ne
  · exact ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩
  have hΩ : omegaTube d ℓ ⊆ charDomain hd U a := (omegaTube_subset_of_le hℓ'.le).trans hΩ'
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1))
  obtain ⟨C_F, hCF0, hCF⟩ :=
    exists_tubeIntegrand_deriv_bound hU ha hinc hδ hΩ hstrip hζ hζ_cd hv hX hX_ne hX_pos
  let C₀ : ℝ := ((2 : ℝ) ^ d - 1) * (A + 1) ^ d * C_F
  refine ⟨max C₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x hx h ε Δs hh hhδ hε hΔs hΔA ↦ ?_⟩
  let c : ℝ := Δs / ε
  have hc0 : 0 < c := div_pos hΔs hε
  have hcA : c ≤ A := (div_le_iff₀ hε).mpr hΔA
  let T := firstCoordScaleEquiv hd hc0.ne'
  let F_x := tubeIntegrand hd U a v ζ ℓ h x
  let G_x : CoordinateSpace d → ℝ := fun p ↦ c * F_x (T p)
  have hF_cd := contDiff_tubeIntegrand hU ha hinc hδ hΩ hstrip hζ hζ_cd hv hX hX_ne hX_pos hx hh hhδ
  have hF_supp := hasCompactSupport_tubeIntegrand hU ha1 hinc hδ hΩ hstrip hζ (v := v)
    hX hX_ne hX_pos hx hh hhδ
  have hG_cd : ContDiff ℝ d G_x :=
    contDiff_const.mul (hF_cd.comp T.contDiff)
  have hG_supp : HasCompactSupport G_x :=
    (hF_supp.comp_homeomorph T.toHomeomorph).mul_left
  have hrav := Quadrature.abs_integral_sub_latticeSum_le_of_hasCompactSupport
    (le_refl d) hε hG_cd hG_supp 0
  have hint_G : ∫ p : CoordinateSpace d, G_x p = kernelConv d ζ h v x := by
    have heq : (fun p ↦ G_x p) = fun p ↦ c * F_x (T p) := rfl
    rw [heq, MeasureTheory.integral_const_mul,
      integral_comp_firstCoordScaleEquiv hd hc0 hF_cd.continuous hF_supp,
      ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    exact integral_tubeIntegrand_eq_kernelConv hU ha hinc hδ hΩ hstrip hζ hζ_cd hv hX hX_ne
      hX_pos hx hh hhδ
  have hsum_G : ∑' k : Fin d → ℤ, ε ^ d * G_x (0 + Quadrature.latticePoint d ε k) =
      discrApprox hd U a v ζ ℓ h ε Δs x :=
    tsum_scaled_tubeIntegrand_eq_discrApprox hU ha1 hinc hℓ' hδ hΩ' hstrip hζ hX hX_ne hX_pos
      hx hh hhδ hε hΔs
  have hderiv_G : ∀ p : CoordinateSpace d,
      ‖iteratedFDeriv ℝ d G_x p‖ ≤ c * (max 1 A) ^ d * ‖iteratedFDeriv ℝ d F_x (T p)‖ := by
    intro p
    have hcomp_cd : ContDiff ℝ d (F_x ∘ T) := hF_cd.comp T.contDiff
    have heq_G : G_x = c • (F_x ∘ T) := rfl
    rw [heq_G, iteratedFDeriv_const_smul_apply hcomp_cd.contDiffAt, norm_smul,
      Real.norm_of_nonneg hc0.le]
    have hle := ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le T F_x p d
    have hT_norm := pow_le_pow_left₀ (norm_nonneg _) (norm_firstCoordScaleEquiv_le hd hc0 hcA) d
    calc c * ‖iteratedFDeriv ℝ d (F_x ∘ T) p‖
        ≤ c * (‖(T : CoordinateSpace d →L[ℝ] CoordinateSpace d)‖ ^ d *
            ‖iteratedFDeriv ℝ d F_x (T p)‖) := mul_le_mul_of_nonneg_left hle hc0.le
      _ ≤ c * ((max 1 A) ^ d * ‖iteratedFDeriv ℝ d F_x (T p)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)) hc0.le
      _ = c * (max 1 A) ^ d * ‖iteratedFDeriv ℝ d F_x (T p)‖ := by ring
  have hint_norm_G : ∫ p : CoordinateSpace d, ‖iteratedFDeriv ℝ d G_x p‖ ≤
      (max 1 A) ^ d * C_F * h⁻¹ ^ d := by
    have hG_int : Integrable (fun p : CoordinateSpace d ↦ ‖iteratedFDeriv ℝ d G_x p‖) :=
      (hG_cd.continuous_iteratedFDeriv le_rfl).norm.integrable_of_hasCompactSupport
        (hG_supp.iteratedFDeriv d).norm
    have hF_norm_cont : Continuous (fun z : CoordinateSpace d ↦ ‖iteratedFDeriv ℝ d F_x z‖) :=
      (hF_cd.continuous_iteratedFDeriv le_rfl).norm
    have hF_norm_supp :
        HasCompactSupport (fun z : CoordinateSpace d ↦ ‖iteratedFDeriv ℝ d F_x z‖) :=
      (hF_supp.iteratedFDeriv d).norm
    have hFT_int : Integrable (fun p : CoordinateSpace d ↦
        c * (max 1 A) ^ d * ‖iteratedFDeriv ℝ d F_x (T p)‖) :=
      ((hF_norm_cont.comp T.continuous).integrable_of_hasCompactSupport
        (hF_norm_supp.comp_homeomorph T.toHomeomorph)).const_mul (c * (max 1 A) ^ d)
    calc ∫ p : CoordinateSpace d, ‖iteratedFDeriv ℝ d G_x p‖
        ≤ ∫ p : CoordinateSpace d, c * (max 1 A) ^ d * ‖iteratedFDeriv ℝ d F_x (T p)‖ :=
          MeasureTheory.integral_mono hG_int hFT_int hderiv_G
      _ = c * (max 1 A) ^ d * ∫ p : CoordinateSpace d, ‖iteratedFDeriv ℝ d F_x (T p)‖ :=
          MeasureTheory.integral_const_mul _ _
      _ = c * (max 1 A) ^ d * (c⁻¹ * ∫ z : CoordinateSpace d, ‖iteratedFDeriv ℝ d F_x z‖) := by
          rw [integral_comp_firstCoordScaleEquiv hd hc0 hF_norm_cont hF_norm_supp]
      _ = (max 1 A) ^ d * ∫ z : CoordinateSpace d, ‖iteratedFDeriv ℝ d F_x z‖ := by
          rw [mul_comm c ((max 1 A) ^ d), mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc0.ne',
            one_mul]
      _ ≤ (max 1 A) ^ d * (C_F * h⁻¹ ^ d) :=
          mul_le_mul_of_nonneg_left (hCF x hx hh hhδ) (by positivity)
      _ = (max 1 A) ^ d * C_F * h⁻¹ ^ d := by ring
  have h2d : 0 ≤ (2 : ℝ) ^ d - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow d 2 (by norm_num))
  rw [hint_G, hsum_G] at hrav
  calc |kernelConv d ζ h v x - discrApprox hd U a v ζ ℓ h ε Δs x|
      ≤ ((2 : ℝ) ^ d - 1) * ε ^ d * ∫ p : CoordinateSpace d, ‖iteratedFDeriv ℝ d G_x p‖ := hrav
    _ ≤ ((2 : ℝ) ^ d - 1) * ε ^ d * ((max 1 A) ^ d * C_F * h⁻¹ ^ d) :=
        mul_le_mul_of_nonneg_left hint_norm_G (mul_nonneg h2d (pow_nonneg hε.le d))
    _ ≤ ((2 : ℝ) ^ d - 1) * ε ^ d * ((A + 1) ^ d * C_F * h⁻¹ ^ d) := by
        have hmaxA : max 1 A ≤ A + 1 := max_le (by linarith) (by linarith)
        gcongr
    _ = C₀ * (ε / h) ^ d := by
        rw [div_eq_mul_inv, mul_pow]
        dsimp only [C₀]
        ring
    _ ≤ max C₀ 1 * (ε / h) ^ d :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (div_nonneg hε.le hh.le) d)

end QuadratureErrorProof

/-! ### 3. Constant-Function Rescaled-Weight Bound `(eq_Ds_rho2)` -/

section WeightSumBound

variable {d : ℕ}

private lemma kernelConv_one {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {h : ℝ} (hh : 0 < h)
    (x : CoordinateSpace d) :
    kernelConv d ζ h (1 : CoordinateSpace d → ℝ) x = 1 := by
  rw [kernelConv_apply]
  have heq :
      (fun y : CoordinateSpace d ↦ (1 : CoordinateSpace d → ℝ) y * scaledKernel d ζ h (x - y)) =
        fun y ↦ scaledKernel d ζ h (x - y) := funext fun y ↦ one_mul _
  rw [heq, MeasureTheory.integral_sub_left_eq_self (scaledKernel d ζ h) volume x,
    integral_scaledKernel_eq_one hζ hh]

/-- **Uniform rescaled-weight bound `(eq_Ds_rho2)`** (Section 3.4): applying
`exists_quadrature_err_on_compact` to the constant function `1` yields `C_W > 0` such that
`|1 - discrApprox hd U a 1 ζ ℓ h ε Δs x| ≤ C_W (ε / h)^d` and
`discrApprox hd U a 1 ζ ℓ h ε Δs x ≤ 1 + C_W B^d` for all `x ∈ X`, `0 < h ≤ δ`,
`0 < ε ≤ B h`, and `0 < Δs ≤ A ε`. -/
theorem exists_discrApprox_one_bound_on_compact {d : ℕ} {hd : 2 ≤ d}
    {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {ℓ ℓ' δ : ℝ} (hℓ' : ℓ < ℓ') (hδ : 0 < δ)
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace d)
    {A B : ℝ} (hA : 0 < A) :
    ∃ C_W > 0, ∀ x ∈ X, ∀ {h ε Δs : ℝ},
      0 < h → h ≤ δ → 0 < ε → ε ≤ B * h → 0 < Δs → Δs ≤ A * ε →
      |1 - discrApprox hd U a 1 ζ ℓ h ε Δs x| ≤ C_W * (ε / h) ^ d ∧
        discrApprox hd U a 1 ζ ℓ h ε Δs x ≤ 1 + C_W * B ^ d := by
  obtain ⟨C_W, hCW, hbd⟩ := exists_quadrature_err_on_compact hU ha hinc hℓ' hδ hΩ' hstrip hζ
    hζ_cd (contDiffOn_const (c := (1 : ℝ))) hX hX_pos hA
  refine ⟨C_W, hCW, fun x hx h ε Δs hh hhδ hε hεB hΔs hΔA ↦ ?_⟩
  have h1 := hbd x hx hh hhδ hε hΔs hΔA
  change |kernelConv d ζ h (1 : CoordinateSpace d → ℝ) x -
    discrApprox hd U a 1 ζ ℓ h ε Δs x| ≤ C_W * (ε / h) ^ d at h1
  rw [kernelConv_one hζ hh x] at h1
  refine ⟨h1, ?_⟩
  have hsub : discrApprox hd U a 1 ζ ℓ h ε Δs x ≤ 1 + C_W * (ε / h) ^ d := by
    linarith [(abs_le.mp h1).1]
  have hratio : ε / h ≤ B := (div_le_iff₀ hh).mpr hεB
  have hpow : (ε / h) ^ d ≤ B ^ d := pow_le_pow_left₀ (div_nonneg hε.le hh.le) hratio d
  linarith [mul_le_mul_of_nonneg_left hpow hCW.le]

end WeightSumBound

end Papers.arxiv_2511_08774

end
