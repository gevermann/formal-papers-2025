module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.RobinNeumann
public import Papers.arxiv_2501_08746.ExpSourceTransform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2.2 (Part 2): Parametric Solution & `(13d)^*` Counterexample (`arXiv:2501.08746`)

Formalizes Theorem 2.12 (`\label{sol.1}`, `main.tex:591-616`), the `(13d)^*` counterexample
disproof, and the `ε = 0` Neumann non-vacuity witness under standard Lean axioms:
- `expSourceCoordY_coleHopfTransform`, `expSourceBoundaryY_X0_eq_parametricY0FromW`,
  `expSourceBoundaryY_X1_eq_parametricY1FromW`, `partialSpace_coleHopfTransform`,
  `parametricPsiFromW_eq_of_reciprocal`, `expSourceTransformTheta_parametricYFromW`
- `theorem_2_12_parametric_sol_robin_neumann`
- `theorem_2_12_convective_P4Star_printed_false`
- `exists_neumann_P1Star_to_P4Star_solution`
-/

public section

noncomputable section

open MeasureTheory Filter Set Real intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

/-! ### 3. Theorem 2.12: Parametric `(P_4^*)` Solution & `(13d)^*` Disproof (`main.tex:591-616`) -/

/-- Coordinate transform `expSourceCoordY m (coleHopfTransform σ w z t) = parametricYFromW` (20). -/
theorem expSourceCoordY_coleHopfTransform (σ m : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) :
    expSourceCoordY m (coleHopfTransform σ w z t) = parametricYFromW σ m w z t :=
  (parametricYFromW_eq_expSourceCoordY_coleHopf σ m w z t).symm

/-- `expSourceBoundaryY m (reciprocalBoundaryX0 (coleHopfTransform σ w)) = parametricY0FromW`. -/
theorem expSourceBoundaryY_X0_eq_parametricY0FromW (σ m : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    expSourceBoundaryY m (reciprocalBoundaryX0 (coleHopfTransform σ w)) t =
      parametricY0FromW σ m w t :=
  (parametricY0FromW_eq_expSourceBoundaryY σ m w t).symm

/-- `expSourceBoundaryY m (reciprocalBoundaryX1 (coleHopfTransform σ w) s) = parametricY1FromW`. -/
theorem expSourceBoundaryY_X1_eq_parametricY1FromW
    (σ m : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    expSourceBoundaryY m (reciprocalBoundaryX1 (coleHopfTransform σ w) s) t =
      parametricY1FromW σ m w s t :=
  (parametricY1FromW_eq_expSourceBoundaryY σ m w s t).symm

/-- Quotient-rule spatial derivative `x_z = -(2/σ)((w_{zz} w - w_z^2)/w^2)` (`main.tex:561`). -/
theorem partialSpace_coleHopfTransform {σ : ℝ} {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hd1 : DifferentiableAt ℝ (fun ξ ↦ w ξ t) z)
    (hd2 : DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ t) z) (hw : w z t ≠ 0) :
    partialSpace (coleHopfTransform σ w) z t =
      -(2 / σ) * ((partialSpace2 w z t * w z t - (partialSpace w z t) ^ 2) / (w z t) ^ 2) := by
  have h3 : HasDerivAt (fun ξ ↦ coleHopfTransform σ w ξ t)
      (-(2 / σ) * ((partialSpace2 w z t * w z t -
        partialSpace w z t * partialSpace w z t) / (w z t) ^ 2)) z := by
    simp only [coleHopfTransform_apply]
    exact ((hasDerivAt_partialSpace2 hd2).div (hasDerivAt_partialSpace hd1) hw).const_mul
      (-(2 / σ))
  rw [partialSpace_apply, h3.deriv]; ring

/-- Under `Ψ(x(z, t), t) = (x_z(z, t))⁻¹`, `Ψ(x(z, t), t) = parametricPsiFromW σ w z t`. -/
theorem parametricPsiFromW_eq_of_reciprocal {σ : ℝ} {w Ψ : ℝ → ℝ → ℝ} {z t : ℝ} (hσ : σ ≠ 0)
    (hΨ : Ψ (coleHopfTransform σ w z t) t = (partialSpace (coleHopfTransform σ w) z t)⁻¹)
    (hxz : partialSpace (coleHopfTransform σ w) z t =
      -(2 / σ) * ((partialSpace2 w z t * w z t - (partialSpace w z t) ^ 2) / (w z t) ^ 2)) :
    Ψ (coleHopfTransform σ w z t) t = parametricPsiFromW σ w z t := by
  rw [hΨ, hxz, parametricPsiFromW_apply]; field_simp [hσ]

/-- Evaluating `θ = expSourceTransformTheta m Ψ` at `parametricYFromW` yields (19). -/
theorem expSourceTransformTheta_parametricYFromW {σ m : ℝ} {w Ψ : ℝ → ℝ → ℝ} {z t : ℝ}
    (hσ : σ ≠ 0) (hm : m ≠ 0) (hw : w z t ≠ 0)
    (hlog_pos : 0 < 1 - 2 * m * partialSpace w z t / (σ * w z t))
    (hΨ : Ψ (coleHopfTransform σ w z t) t = parametricPsiFromW σ w z t) :
    expSourceTransformTheta m Ψ (parametricYFromW σ m w z t) t =
      parametricThetaFromW σ m w z t :=
  (parametricThetaFromW_eq_expSourceTransformTheta hσ hm hw
    (by rw [coleHopfTransform_apply]; convert hlog_pos using 1; ring) hΨ).symm

private def zCondRN (σ : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (x t z : ℝ) : Prop :=
  coleHopfTransform σ w z t = x ∧
    ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (uIcc 0 z ∪ uIcc z (s t)) ∧
    ∀ ξ ∈ uIcc 0 z ∪ uIcc z (s t), DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
      0 < partialSpace (coleHopfTransform σ w) ξ t

private theorem z_spec_Icc_rn {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t a b x : ℝ}
    (ha : a ≤ 0) (hs : 0 ≤ s t) (hb : s t ≤ b)
    (hx_c : ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (Icc a b))
    (hx_d : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
      0 < partialSpace (coleHopfTransform σ w) ξ t)
    (hx : x ∈ Icc (coleHopfTransform σ w a t) (coleHopfTransform σ w b t)) :
    hodographZFromW σ w s x t ∈ Icc a b ∧
      coleHopfTransform σ w (hodographZFromW σ w s x t) t = x := by
  let f := fun ξ ↦ coleHopfTransform σ w ξ t
  have z_uniq {z₁ z₂ : ℝ} (h1 : zCondRN σ w s x t z₁) (h2 : zCondRN σ w s x t z₂) : z₁ = z₂ := by
    have hm {z : ℝ} (hz : zCondRN σ w s x t z) : StrictMonoOn f (uIcc 0 z) :=
      strictMonoOn_of_deriv_pos (convex_uIcc 0 z) (hz.2.1.mono subset_union_left) fun ξ hξ ↦
        partialSpace_apply .. ▸ (hz.2.2 ξ (Or.inl (interior_subset hξ))).2
    have h_imp {a b : ℝ} (hab : a < b) (ha' : StrictMonoOn f (uIcc 0 a))
        (hb' : StrictMonoOn f (uIcc 0 b)) : f a < f b := (le_or_gt b 0).elim
      (fun hb0 ↦ ha' right_mem_uIcc (mem_uIcc.mpr (Or.inr ⟨hab.le, hb0⟩)) hab) fun hb0 ↦
      (lt_or_ge a 0).elim (fun ha0 ↦ (ha' right_mem_uIcc left_mem_uIcc ha0).trans
        (hb' left_mem_uIcc right_mem_uIcc hb0))
        fun ha0 ↦ hb' (mem_uIcc.mpr (Or.inl ⟨ha0, hab.le⟩)) right_mem_uIcc hab
    exact (lt_trichotomy z₁ z₂).elim (fun h ↦ absurd (h1.1.trans h2.1.symm)
      (h_imp h (hm h1) (hm h2)).ne) fun h ↦ h.elim id fun h ↦ absurd (h2.1.trans h1.1.symm)
        (h_imp h (hm h2) (hm h1)).ne
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc (ha.trans (hs.trans hb)) hx_c hx
  have hsub := union_subset (uIcc_subset_Icc ⟨ha, hs.trans hb⟩ hz_mem)
    (uIcc_subset_Icc hz_mem ⟨ha.trans hs, hb⟩)
  have h2 : zCondRN σ w s x t z := ⟨hz_eq, hx_c.mono hsub, fun ξ hξ ↦ hx_d ξ (hsub hξ)⟩
  rw [show hodographZFromW σ w s x t = z from hodographZFromW_apply .. ▸
    z_uniq (Classical.epsilon_spec ⟨z, h2⟩) h2]; exact ⟨hz_mem, hz_eq⟩

private theorem z_coleHopf_eq_rn {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t : ℝ}
    (hs : 0 ≤ s t) {z : ℝ} (hz : z ∈ Icc 0 (s t))
    (hx_c : ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (Icc 0 (s t)))
    (hx_d : ∀ ξ ∈ Icc 0 (s t), DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
      0 < partialSpace (coleHopfTransform σ w) ξ t) :
    hodographZFromW σ w s (coleHopfTransform σ w z t) t = z :=
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 (s t)) hx_c fun ξ hξ ↦
    partialSpace_apply .. ▸ (hx_d ξ (interior_subset hξ)).2
  let ⟨hmem, heq⟩ := z_spec_Icc_rn le_rfl hs le_rfl hx_c hx_d
    ⟨hm.monotoneOn ⟨le_rfl, hs⟩ hz hz.1, hm.monotoneOn hz ⟨hs, le_rfl⟩ hz.2⟩
  hm.injOn hmem hz heq

private theorem cd_dir_rn {u g : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ} {v : ℝ × ℝ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry u) p)
    (hg : ∀ q, DifferentiableAt ℝ (Function.uncurry u) q →
      g q.1 q.2 = fderiv ℝ (Function.uncurry u) q v) :
    ContDiffAt ℝ n (Function.uncurry g) p :=
  ((hu.fderiv_right (by norm_cast)).clm_apply contDiffAt_const : ContDiffAt ℝ n
    (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q v) p).congr_of_eventuallyEq
    ((hu.eventually (by simp)).mono fun q hq ↦ hg q (hq.differentiableAt (by simp)))

private theorem cd_x_rn {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry u) p) :
    ContDiffAt ℝ n (Function.uncurry (partialSpace u)) p :=
  cd_dir_rn hu fun q hq ↦ by
    rw [partialSpace_apply]
    exact (hq.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv

private theorem cd_t_rn {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry u) p) :
    ContDiffAt ℝ n (Function.uncurry (partialTime u)) p :=
  cd_dir_rn hu fun q hq ↦ by
    rw [partialTime_apply]
    exact (hq.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv

private theorem cd_xx_rn {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 2 : ℕ) (Function.uncurry u) p) :
    ContDiffAt ℝ n (Function.uncurry (partialSpace2 u)) p :=
  (cd_x_rn (n := n) (cd_x_rn (n := n + 1) hu)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨z, t⟩ ↦ (partialSpace_partialSpace u z t).symm)

private theorem cd_xxx_rn {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 3 : ℕ) (Function.uncurry u) p) :
    ContDiffAt ℝ n (Function.uncurry (partialSpace3 u)) p :=
  (cd_x_rn (n := n) (cd_xx_rn (n := n + 1) hu)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨z, t⟩ ↦ (partialSpace_partialSpace2 u z t).symm)

private theorem diff_x_cd_rn {u : ℝ → ℝ → ℝ} {z t : ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry u) (z, t)) :
    DifferentiableAt ℝ (fun ξ ↦ u ξ t) z :=
  (hu.differentiableAt (by simp)).comp (f := fun ξ ↦ (ξ, t)) z
    (differentiableAt_id.prodMk (differentiableAt_const t))

private theorem ch_partialSpace_rn (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) (hw : w z t ≠ 0)
    (hd_w : DifferentiableAt ℝ (fun ξ ↦ w ξ t) z)
    (hd_wz : DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ t) z) :
    partialSpace (coleHopfTransform σ w) z t =
      -(2 / σ) * (partialSpace2 w z t / w z t - (partialSpace w z t) ^ 2 / (w z t) ^ 2) := by
  rw [partialSpace_coleHopfTransform hd_w hd_wz hw]; field_simp [hw]

private theorem ch_partialTime_rn (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) (hw : w z t ≠ 0)
    (hd_w : DifferentiableAt ℝ (fun τ ↦ w z τ) t)
    (hd_wz : DifferentiableAt ℝ (fun τ ↦ partialSpace w z τ) t) :
    partialTime (coleHopfTransform σ w) z t =
      -(2 / σ) * (partialTime (partialSpace w) z t / w z t -
        partialSpace w z t * partialTime w z t / (w z t) ^ 2) := by
  have h3 : HasDerivAt (fun τ ↦ coleHopfTransform σ w z τ)
      (-(2 / σ) * ((partialTime (partialSpace w) z t * w z t -
        partialSpace w z t * partialTime w z t) / (w z t) ^ 2)) t := by
    simp only [coleHopfTransform_apply]
    exact ((hasDerivAt_partialTime hd_wz).div (hasDerivAt_partialTime hd_w) hw).const_mul
      (-(2 / σ))
  rw [partialTime_apply, h3.deriv]; field_simp [hw]

private theorem ch_partialSpace2_rn (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ)
    (hw_nhds : ∀ᶠ ξ in 𝓝 z, w ξ t ≠ 0 ∧ DifferentiableAt ℝ (fun η ↦ w η t) ξ ∧
      DifferentiableAt ℝ (fun η ↦ partialSpace w η t) ξ)
    (hd_wzz : DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ t) z) :
    partialSpace2 (coleHopfTransform σ w) z t =
      -(2 / σ) * (partialSpace3 w z t / w z t -
        3 * partialSpace w z t * partialSpace2 w z t / (w z t) ^ 2 +
        2 * (partialSpace w z t) ^ 3 / (w z t) ^ 3) := by
  rcases hw_nhds.self_of_nhds with ⟨hw, hd_w, hd_wz⟩
  have h1 := hasDerivAt_partialSpace hd_w
  have hq := (hasDerivAt_partialSpace2 hd_wz).div h1 hw
  have hq1 := (hasDerivAt_partialSpace3 hd_wzz).div h1 hw
  let d := (partialSpace2 w z t * w z t - partialSpace w z t * partialSpace w z t) / (w z t) ^ 2
  have hq2 : HasDerivAt (fun ξ ↦ (partialSpace w ξ t) ^ 2 / (w ξ t) ^ 2)
      (d * (partialSpace w z t / w z t) + (partialSpace w z t / w z t) * d) z := by
    convert hq.fun_mul hq using 1
    ext ξ; dsimp only [Pi.div_apply]; rw [sq, sq, div_mul_div_comm]
  have hev : (fun ξ ↦ -(2 / σ) * (partialSpace2 w ξ t / w ξ t -
      (partialSpace w ξ t) ^ 2 / (w ξ t) ^ 2)) =ᶠ[𝓝 z]
      deriv (fun ξ ↦ coleHopfTransform σ w ξ t) := by
    filter_upwards [hw_nhds] with ξ ⟨hξw, hξdw, hξdwz⟩
    rw [← partialSpace_apply]
    exact (ch_partialSpace_rn σ w ξ t hξw hξdw hξdwz).symm
  rw [partialSpace2_apply,
    (((hq1.sub hq2).const_mul (-(2 / σ))).congr_of_eventuallyEq hev.symm).deriv]
  dsimp only [d]; field_simp [hw]; ring

private theorem diff_xx_ch_rn {σ : ℝ} {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hw : ContDiffAt ℝ 3 (Function.uncurry w) (z, t)) (hw_ne : w z t ≠ 0)
    (hd_wzzz : DifferentiableAt ℝ (fun ξ ↦ partialSpace3 w ξ t) z) :
    DifferentiableAt ℝ (fun ξ ↦ partialSpace2 (coleHopfTransform σ w) ξ t) z :=
  have h3 := ((continuousAt_id' z).prodMk continuousAt_const).tendsto.eventually
    (hw.eventually (by simp))
  have hc := hw.continuousAt.comp (f :=
    fun ξ ↦ (ξ, t)) ((continuousAt_id' z).prodMk continuousAt_const)
  have hd_w := diff_x_cd_rn hw; have hd_wz := diff_x_cd_rn (cd_x_rn (n := 2) hw)
  ((((hd_wzzz.div hd_w hw_ne).sub (((hd_wz.const_mul 3).mul (diff_x_cd_rn (cd_xx_rn (n :=
    1) hw))).div
    (hd_w.pow 2) (pow_ne_zero 2 hw_ne))).add (((hd_wz.pow 3).const_mul 2).div (hd_w.pow 3)
      (pow_ne_zero 3 hw_ne))).const_mul _).congr_of_eventuallyEq
    ((h3.and ((h3.and (hc.eventually_ne hw_ne)).mono fun ξ ⟨hξ3, hξne⟩ ↦
      ⟨hξne, diff_x_cd_rn hξ3, diff_x_cd_rn (cd_x_rn (n := 2) hξ3)⟩).eventually_nhds).mono
      fun ξ ⟨hξ3, hξ⟩ ↦ ch_partialSpace2_rn σ w ξ t hξ (diff_x_cd_rn (cd_xx_rn (n := 1) hξ3)))

private theorem hodograph_box_rn {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {U : Set (ℝ × ℝ)} {t₀ : ℝ}
    (hσ : 0 < σ) (ht₀ : 0 < t₀) (hs_pos : ∀ τ, 0 < τ → 0 < s τ) (hs_cont : ContinuousAt s t₀)
    (hU_open : IsOpen U) (hU_sub : closedMovingSlice s ⊆ U)
    (hU_props : ∀ q ∈ U, ContDiffAt ℝ 3 (Function.uncurry w) q ∧ w q.1 q.2 ≠ 0 ∧
      ContDiffAt ℝ 2 (Function.uncurry (coleHopfTransform σ w)) q)
    (hxz_pos : ∀ p ∈ closedMovingSlice s, 0 < partialSpace (coleHopfTransform σ w) p.1 p.2) :
    let x := coleHopfTransform σ w; let Ψ := hodographPsiFromW σ w s; let z := hodographZFromW σ w s
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Icc (x 0 t₀) (x (s t₀) t₀) ×ˢ {t₀} ⊆ W ∧
      ∀ q ∈ W, DifferentiableAt ℝ (Function.uncurry Ψ) q ∧ partialSpace Ψ q.1 q.2 =
        -partialSpace2 x (z q.1 q.2) q.2 / (partialSpace x (z q.1 q.2) q.2) ^ 3 ∧ ContinuousAt
        (Function.uncurry (partialSpace Ψ)) q ∧ ContinuousAt (Function.uncurry (partialTime Ψ)) q
        ∧ DifferentiableAt ℝ (fun ξ ↦ z ξ q.2) q.1 ∧ (x 0 q.2 < q.1 → q.1 < x (s q.2) q.2 →
        0 < q.2 → (z q.1 q.2, q.2) ∈ movingDomain s) ∧
          Ψ q.1 q.2 = (partialSpace x (z q.1 q.2) q.2)⁻¹ := by
  intro x Ψ z
  let U₁ := (U ∩ Prod.snd ⁻¹' Ioi 0) ∩ (fun q : ℝ × ℝ ↦ partialSpace x q.1 q.2) ⁻¹' Ioi 0
  have hU₁_open : IsOpen U₁ := ContinuousOn.isOpen_inter_preimage (fun q hq ↦
    (cd_x_rn (n := 1) (hU_props q hq.1).2.2).continuousAt.continuousWithinAt)
    (hU_open.inter (continuous_snd.isOpen_preimage _ isOpen_Ioi)) isOpen_Ioi
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := ((isCompact_Icc (a := 0) (b := s t₀)).prod
    (isCompact_singleton (x := t₀))).exists_thickening_subset_open hU₁_open fun ⟨ζ, τ⟩ h ↦ by
    rcases mem_singleton_iff.mp h.2 with rfl
    have hm := mem_closedMovingSlice_iff.mpr ⟨ht₀, h.1.1, h.1.2⟩; exact ⟨⟨hU_sub hm, ht₀⟩,
      hxz_pos _ hm⟩
  let a := -(δ / 2); let b := s t₀ + δ / 2; have hab₀ : a < 0 ∧ s t₀ < b :=
    ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hrect {ζ τ : ℝ} (hζ : ζ ∈ Icc a b) (hτ : |τ - t₀| < δ / 2) : (ζ, τ) ∈ U₁ := by
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(max 0 (min (s t₀) ζ), t₀),
      ⟨⟨le_max_left _ _, max_le (hs_pos t₀ ht₀).le (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    have hdz : |ζ - max 0 (min (s t₀) ζ)| ≤ δ / 2 := by
      have hs0 := (hs_pos t₀ ht₀).le; dsimp [a, b] at hζ; simp only [min_def, max_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hζ.1, hζ.2, hδ_pos]
    rw [Prod.dist_eq, Real.dist_eq,
      Real.dist_eq]; exact max_lt (hdz.trans_lt (by linarith)) (hτ.trans (by linarith))
  have hx_cd {ζ τ : ℝ} (hζ : ζ ∈ Icc a b) (hτ : |τ - t₀| < δ / 2) :=
    (hU_props _ (hrect hζ hτ).1.1).2.2
  have cont_x {u : ℝ → ℝ → ℝ} {ζ τ : ℝ} (hu : ContinuousAt (Function.uncurry u) (ζ, τ)) :=
    hu.comp (f := fun ξ ↦ (ξ, τ)) ((continuousAt_id' ζ).prodMk continuousAt_const)
  have hx_mono {τ : ℝ} (hτ : |τ - t₀| < δ / 2) : StrictMonoOn (fun ζ ↦ x ζ τ) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) (fun ζ hζ ↦
      (cont_x (hx_cd hζ hτ).continuousAt).continuousWithinAt) fun ζ hζ ↦
      partialSpace_apply .. ▸ (hrect (interior_subset hζ) hτ).2
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.continuousAt_iff.mp hs_cont (δ / 2) (half_pos hδ_pos)
  let ε₁ := min ε₀ (min (δ / 2) (t₀ / 2))
  have ht_ok {τ : ℝ} (hτ : |τ - t₀| < ε₁) : 0 < τ ∧ 0 < s τ ∧ s τ < b ∧ |τ - t₀| < δ / 2 :=
    have hτ_pos : 0 < τ := by
      linarith [(abs_lt.mp (hτ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1]
    ⟨hτ_pos, hs_pos τ hτ_pos, by dsimp [b]; linarith [(abs_lt.mp (by
      simpa [Real.dist_eq] using hε₀ (by
        simpa [Real.dist_eq] using hτ.trans_le (min_le_left _ _)))).2],
      hτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have ht₀_d : |t₀ - t₀| < δ / 2 := by simpa using half_pos hδ_pos
  have hab : a ≤ b := by dsimp [a, b]; linarith [hs_pos t₀ ht₀]
  let η := min (x 0 t₀ - x a t₀) (x b t₀ - x (s t₀) t₀) / 2
  have hη_pos : 0 < η := half_pos (lt_min (sub_pos.mpr (hx_mono ht₀_d ⟨le_rfl, hab⟩
    ⟨hab₀.1.le, (hs_pos t₀ ht₀).le.trans hab₀.2.le⟩ hab₀.1)) (sub_pos.mpr (hx_mono ht₀_d
      ⟨hab₀.1.le.trans (hs_pos t₀ ht₀).le, hab₀.2.le⟩ ⟨hab, le_rfl⟩ hab₀.2)))
  have hcd {c : ℝ} (hc : c ∈ Icc a b) := Metric.continuousAt_iff.mp
    ((hx_cd hc ht₀_d).continuousAt.comp (f :=
      fun τ' ↦ (c, τ')) (continuousAt_const.prodMk (continuousAt_id' t₀))) η hη_pos
  obtain ⟨εa, hεa_pos, hεa⟩ := hcd ⟨le_rfl, hab⟩; obtain ⟨εb, hεb_pos, hεb⟩ := hcd ⟨hab, le_rfl⟩
  let ε₂ := min ε₁ (min εa εb)
  let W := Ioo (x 0 t₀ - η) (x (s t₀) t₀ + η) ×ˢ Ioo (t₀ - ε₂) (t₀ + ε₂)
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hW_sub : Icc (x 0 t₀) (x (s t₀) t₀) ×ˢ {t₀} ⊆ W := fun ⟨ξ, τ⟩ ⟨hξ, hτ⟩ ↦ by
    rcases mem_singleton_iff.mp hτ with rfl
    have hε₂ := lt_min (lt_min hε₀_pos (lt_min (half_pos hδ_pos) (half_pos ht₀)))
      (lt_min hεa_pos hεb_pos)
    exact ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, ⟨by linarith, by linarith⟩⟩
  have hW_mem {q : ℝ × ℝ} (hq : q ∈ W) : 0 < q.2 ∧ 0 < s q.2 ∧ s q.2 < b ∧ |q.2 - t₀| < δ / 2 ∧
      z q.1 q.2 ∈ Ioo a b ∧ (z q.1 q.2, q.2) ∈ U₁ ∧ x (z q.1 q.2) q.2 = q.1 := by
    rcases q with ⟨ξ, τ⟩; have hτ2 : |τ - t₀| < ε₂ :=
      abs_lt.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    obtain ⟨hτ_pos, hsτ_pos, hsτ_b, hτ_d⟩ := ht_ok (hτ2.trans_le (min_le_left _ _))
    have hda := (abs_lt.mp (by simpa [Real.dist_eq] using hεa (by
      simpa [Real.dist_eq] using hτ2.trans_le ((min_le_right _ _).trans (min_le_left _ _))))).2
    have hdb := (abs_lt.mp (by simpa [Real.dist_eq] using hεb (by
      simpa [Real.dist_eq] using hτ2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).1
    have h2η : 2 * η ≤ x 0 t₀ - x a t₀ ∧ 2 * η ≤ x b t₀ - x (s t₀) t₀ := by
      dsimp [η]; rw [mul_div_cancel₀ _ two_ne_zero]; exact ⟨min_le_left _ _, min_le_right _ _⟩
    obtain ⟨hz_icc, hz_eq⟩ := z_spec_Icc_rn (x := ξ) hab₀.1.le hsτ_pos.le hsτ_b.le
      (fun ζ hζ ↦ (cont_x (hx_cd hζ hτ_d).continuousAt).continuousWithinAt)
      (fun ζ hζ ↦ ⟨diff_x_cd_rn (n := 1) (hx_cd hζ hτ_d), (hrect hζ hτ_d).2⟩)
      ⟨by linarith [hq.1.1, hda, h2η.1], by linarith [hq.1.2, hdb, h2η.2]⟩
    exact ⟨hτ_pos, hsτ_pos, hsτ_b, hτ_d, ⟨lt_of_le_of_ne hz_icc.1 fun h ↦ by
        dsimp [z] at h; rw [← h] at hz_eq; change x a τ = ξ at hz_eq; linarith [hq.1.1, hda, h2η.1],
      lt_of_le_of_ne hz_icc.2 fun h ↦ by
        dsimp [z] at h; rw [h] at hz_eq; change x b τ = ξ at hz_eq; linarith [hq.1.2, hdb, h2η.2]⟩,
      hrect hz_icc hτ_d, hz_eq⟩
  have hz_loc {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ W) : ContinuousAt (Function.uncurry z) q₀ ∧
      HasStrictFDerivAt (Function.uncurry z) ((1 / partialSpace x (z q₀.1 q₀.2) q₀.2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ + (-partialTime x (z q₀.1 q₀.2) q₀.2 /
          partialSpace x (z q₀.1 q₀.2) q₀.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q₀ ∧
      HasDerivAt (fun ξ ↦ z ξ q₀.2) (1 / partialSpace x (z q₀.1 q₀.2) q₀.2) q₀.1 ∧
      HasDerivAt (fun τ ↦ z q₀.1 τ)
        (-partialTime x (z q₀.1 q₀.2) q₀.2 / partialSpace x (z q₀.1 q₀.2) q₀.2) q₀.2 := by
    rcases q₀ with ⟨ξ₀, τ₀⟩; obtain ⟨_, _, _, hτ₀_d, hz₀_ioo, hU₁_q, hz₀_eq⟩ := hW_mem hq₀
    dsimp only at hτ₀_d hz₀_ioo hU₁_q hz₀_eq; let z₀ := z ξ₀ τ₀
    have hx2 := (hU_props _ hU₁_q.1.1).2.2
    have hf := (hx2.differentiableAt (by simp)).hasFDerivAt
    have hs := hx2.hasStrictFDerivAt hf (by simp)
    have hLz : fderiv ℝ (Function.uncurry x) (z₀, τ₀) (1, 0) = partialSpace x z₀ τ₀ :=
      partialSpace_apply x z₀ τ₀ ▸
        (hf.comp_hasDerivAt z₀ ((hasDerivAt_id z₀).prodMk (hasDerivAt_const z₀ τ₀))).deriv.symm
    have hLt : fderiv ℝ (Function.uncurry x) (z₀, τ₀) (0, 1) = partialTime x z₀ τ₀ :=
      partialTime_apply x z₀ τ₀ ▸
        (hf.comp_hasDerivAt τ₀ ((hasDerivAt_const τ₀ z₀).prodMk (hasDerivAt_id τ₀))).deriv.symm
    have hz_c0 : ContinuousAt (Function.uncurry z) (ξ₀, τ₀) := by
      rw [Metric.continuousAt_iff]; intro ε hε
      let m := min (z₀ - a) (b - z₀) / 2
      let δ₁ := min (ε / 2) m
      have hm_pos : 0 < m := half_pos (lt_min (sub_pos.mpr hz₀_ioo.1) (sub_pos.mpr hz₀_ioo.2))
      have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hε) hm_pos
      let z₁ := z₀ - δ₁; let z₂ := z₀ + δ₁
      have hδ₁_m : δ₁ ≤ m := min_le_right _ _
      have hz₁_m : z₁ ∈ Icc a b := ⟨by dsimp [z₁, m] at *; linarith [min_le_left (z₀ - a) (b - z₀)],
        by dsimp [z₁]; linarith [hz₀_ioo.2]⟩
      have hz₂_m : z₂ ∈ Icc a b := ⟨by dsimp [z₂]; linarith [hz₀_ioo.1],
        by dsimp [z₂, m] at *; linarith [min_le_right (z₀ - a) (b - z₀)]⟩
      have hlt₁ : x z₁ τ₀ < ξ₀ := by
        rw [← hz₀_eq]
        exact hx_mono hτ₀_d hz₁_m ⟨hz₀_ioo.1.le, hz₀_ioo.2.le⟩ (by dsimp [z₁]; linarith)
      have hlt₂ : ξ₀ < x z₂ τ₀ := by
        rw [← hz₀_eq]
        exact hx_mono hτ₀_d ⟨hz₀_ioo.1.le, hz₀_ioo.2.le⟩ hz₂_m (by dsimp [z₂]; linarith)
      let η' := min (ξ₀ - x z₁ τ₀) (x z₂ τ₀ - ξ₀) / 2
      have hη'_pos : 0 < η' := half_pos (lt_min (sub_pos.mpr hlt₁) (sub_pos.mpr hlt₂))
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp ((hx_cd hz₁_m hτ₀_d).continuousAt.comp
        (f := fun τ ↦ (z₁, τ)) (continuousAt_const.prodMk (continuousAt_id' τ₀))) η' hη'_pos
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp ((hx_cd hz₂_m hτ₀_d).continuousAt.comp
        (f := fun τ ↦ (z₂, τ)) (continuousAt_const.prodMk (continuousAt_id' τ₀))) η' hη'_pos
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.isOpen_iff.mp hW_open (ξ₀, τ₀) hq₀
      refine ⟨min r₀ (min η' (min r₁ r₂)),
        lt_min hr₀_pos (lt_min hη'_pos (lt_min hr₁_pos hr₂_pos)), fun {p} hp ↦ ?_⟩
      have hmp := hW_mem (hr₀ (Metric.mem_ball.mpr (hp.trans_le (min_le_left _ _))))
      have hp1 : |p.1 - ξ₀| < η' := (max_lt_iff.mp (by
        simpa [Prod.dist_eq, Real.dist_eq] using
          hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1
      have hp2 : dist p.2 τ₀ < min r₁ r₂ := (max_lt_iff.mp (by
        simpa [Prod.dist_eq] using
          hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
      have hd1 := abs_lt.mp (by simpa [Real.dist_eq] using hr₁ (hp2.trans_le (min_le_left _ _)))
      have hd2 := abs_lt.mp (by simpa [Real.dist_eq] using hr₂ (hp2.trans_le (min_le_right _ _)))
      have h2η' : 2 * η' ≤ ξ₀ - x z₁ τ₀ ∧ 2 * η' ≤ x z₂ τ₀ - ξ₀ := by
        dsimp [η']; rw [mul_div_cancel₀ _ two_ne_zero]; exact ⟨min_le_left _ _, min_le_right _ _⟩
      have hx1 : x z₁ p.2 < x (z p.1 p.2) p.2 := by
        rw [hmp.2.2.2.2.2.2]; linarith [hd1.2, (abs_lt.mp hp1).1, h2η'.1]
      have hx2' : x (z p.1 p.2) p.2 < x z₂ p.2 := by
        rw [hmp.2.2.2.2.2.2]; linarith [hd2.1, (abs_lt.mp hp1).2, h2η'.2]
      have hzm : z p.1 p.2 ∈ Icc a b := ⟨hmp.2.2.2.2.1.1.le, hmp.2.2.2.2.1.2.le⟩
      have hlt_l : z₁ < z p.1 p.2 := lt_of_not_ge fun hle ↦ not_lt.mpr
        ((hx_mono hmp.2.2.2.1).monotoneOn hzm hz₁_m hle) hx1
      have hlt_r : z p.1 p.2 < z₂ := lt_of_not_ge fun hle ↦ not_lt.mpr
        ((hx_mono hmp.2.2.2.1).monotoneOn hz₂_m hzm hle) hx2'
      rw [Real.dist_eq, abs_lt]
      change -ε < z p.1 p.2 - z₀ ∧ z p.1 p.2 - z₀ < ε
      refine ⟨by dsimp [z₁] at hlt_l; linarith [min_le_left (ε / 2) m],
        by dsimp [z₂] at hlt_r; linarith [min_le_left (ε / 2) m]⟩
    have hz_at : ContinuousAt (Function.uncurry z) (x z₀ τ₀, τ₀) := hz₀_eq.symm ▸ hz_c0
    have hinv_n : ∀ᶠ p in 𝓝 (x z₀ τ₀, τ₀), x (z p.1 p.2) p.2 = p.1 :=
      hz₀_eq ▸ Filter.Eventually.mono (hW_open.mem_nhds hq₀) fun p hp ↦ (hW_mem hp).2.2.2.2.2.2
    have hz₀_eq' : coleHopfTransform σ w (z ξ₀ τ₀) τ₀ = ξ₀ := hz₀_eq
    have h_tri := And.intro
      (hasStrictFDerivAt_triangular_inv hs hLz hLt hU₁_q.2.ne' (by rw [hz₀_eq']) hz_at hinv_n)
      (And.intro
        (hasDerivAt_triangular_inv_space hs hLz hLt hU₁_q.2.ne' (by rw [hz₀_eq']) hz_at hinv_n)
        (hasDerivAt_triangular_inv_time hs hLz hLt hU₁_q.2.ne' (by rw [hz₀_eq']) hz_at hinv_n))
    dsimp [x] at hz₀_eq; rw [hz₀_eq] at h_tri
    exact ⟨hz_c0, h_tri.1, h_tri.2.1, h_tri.2.2⟩
  have hΨ_eq {q : ℝ × ℝ} (hq : q ∈ W) : Ψ q.1 q.2 = (partialSpace x (z q.1 q.2) q.2)⁻¹ :=
    let hp := hU_props _ (hW_mem hq).2.2.2.2.2.1.1.1
    (hodographPsiFromW_apply ..).trans
      (parametricPsiFromW_eq_inv_partialSpace_coleHopf hσ.ne' hp.2.1
        (diff_x_cd_rn (n := 2) hp.1) (diff_x_cd_rn (n := 1) (cd_x_rn (n := 2) hp.1)))
  have hΨx_eq {q : ℝ × ℝ} (hq : q ∈ W) : partialSpace Ψ q.1 q.2 =
      -partialSpace2 x (z q.1 q.2) q.2 / (partialSpace x (z q.1 q.2) q.2) ^ 3 := by
    have hU₁_q := (hW_mem hq).2.2.2.2.2.1
    rw [partialSpace_apply,
      ((((hasDerivAt_partialSpace2 (diff_x_cd_rn (n := 0) (cd_x_rn (n := 1)
        (hU_props _ hU₁_q.1.1).2.2))).inv hU₁_q.2.ne').comp q.1
        (hz_loc hq).2.2.1).congr_of_eventuallyEq
      ((((continuousAt_id' q.1).prodMk continuousAt_const).tendsto.eventually
        (hW_open.mem_nhds hq)).mono fun ξ hξ ↦ hΨ_eq hξ)).deriv]; ring
  have hΨt_eq {q : ℝ × ℝ} (hq : q ∈ W) : partialTime Ψ q.1 q.2 = -(fderiv ℝ (Function.uncurry
      (partialSpace x)) (z q.1 q.2, q.2) (-partialTime x (z q.1 q.2) q.2 /
      partialSpace x (z q.1 q.2) q.2, 1)) / (partialSpace x (z q.1 q.2) q.2) ^ 2 := by
    have hU₁_q := (hW_mem hq).2.2.2.2.2.1
    have hd := ((cd_x_rn (n :=
      1) (hU_props _ hU₁_q.1.1).2.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun τ ↦ (z q.1 τ, τ)) q.2 ((hz_loc hq).2.2.2.prodMk (hasDerivAt_id q.2))
    rw [partialTime_apply, ((hd.inv hU₁_q.2.ne').congr_of_eventuallyEq
      (((continuousAt_const.prodMk (continuousAt_id' q.2)).tendsto.eventually
        (hW_open.mem_nhds hq)).mono fun τ hτ ↦ hΨ_eq hτ)).deriv]; dsimp [x]
  refine ⟨W, hW_open, hW_sub, fun q hq ↦ ?_⟩
  obtain ⟨_, hsτ_pos, hsτ_b, hτ_d, hz_ioo, hU₁_q, hz_eq⟩ := hW_mem hq
  have hxz_q := hU₁_q.2; have hx_c2q := (hU_props _ hU₁_q.1.1).2.2
  have hxz1 := cd_x_rn (n := 1) hx_c2q; have hz_c := (hz_loc hq).1
  have hxz_c : ContinuousAt (fun p : ℝ × ℝ ↦ partialSpace x (z p.1 p.2) p.2) q :=
    hxz1.continuousAt.comp (f := fun p : ℝ × ℝ ↦ (z p.1 p.2, p.2)) (hz_c.prodMk continuousAt_snd)
  refine ⟨(((hxz1.differentiableAt (by simp)).inv hxz_q.ne').comp (f := fun p : ℝ × ℝ ↦
      (z p.1 p.2, p.2)) q ((hz_loc hq).2.1.hasFDerivAt.differentiableAt.prodMk
      (differentiableAt_snd (𝕜 := ℝ)))).congr_of_eventuallyEq (Filter.Eventually.mono
      (hW_open.mem_nhds hq) fun p hp ↦ hΨ_eq hp), hΨx_eq hq,
    (((cd_xx_rn (n := 0) hx_c2q).continuousAt.comp (f := fun p : ℝ × ℝ ↦ (z p.1 p.2, p.2))
      (hz_c.prodMk continuousAt_snd)).neg.div (hxz_c.pow 3)
        (pow_ne_zero 3 hxz_q.ne')).congr_of_eventuallyEq
      (Filter.Eventually.mono (hW_open.mem_nhds hq) fun p hp ↦ hΨx_eq hp),
    (((((hxz1.fderiv_right (m := 0) (by norm_num)).continuousAt.comp (f := fun p : ℝ × ℝ ↦
      (Function.uncurry z p, p.2)) (hz_c.prodMk continuousAt_snd)).clm_apply
      ((((cd_t_rn (n := 1) hx_c2q).continuousAt.comp (f := fun p : ℝ × ℝ ↦ (z p.1 p.2, p.2))
      (hz_c.prodMk continuousAt_snd)).neg.div hxz_c hxz_q.ne').prodMk continuousAt_const)).neg).div
      (hxz_c.pow 2) (pow_ne_zero 2 hxz_q.ne')).congr_of_eventuallyEq
      (Filter.Eventually.mono (hW_open.mem_nhds hq) fun p hp ↦ hΨt_eq hp),
    (hz_loc hq).2.2.1.differentiableAt, fun hlt0 hlt1 hq2 ↦
      mem_movingDomain_iff.mpr ⟨hq2, lt_of_not_ge fun hle ↦ absurd hlt0 (not_lt.mpr (hz_eq ▸
      (hx_mono hτ_d).monotoneOn ⟨hz_ioo.1.le, hz_ioo.2.le⟩ ⟨hab₀.1.le,
        (hsτ_pos.trans hsτ_b).le⟩ hle)),
      lt_of_not_ge fun hle ↦ absurd hlt1 (not_lt.mpr (hz_eq ▸ (hx_mono hτ_d).monotoneOn
      ⟨(hab₀.1.trans hsτ_pos).le, hsτ_b.le⟩ ⟨hz_ioo.1.le, hz_ioo.2.le⟩ hle))⟩, hΨ_eq hq⟩

private theorem p1_to_p4_star_chain {ε σ m : ℝ} {h L v w_m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hσ : 0 < σ) (hm : 0 < m)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0) (hP1 : IsProblemP1StarSolution ε h L v w_m w s)
    (hs_cont0 : ContinuousWithinAt s (Ici 0) 0) (hw_pos : ∀ p ∈ closedMovingSlice s, 0 < w p.1 p.2)
    (hw_c3 : ∀ p ∈ closedMovingSlice s, ContDiffAt ℝ 3 (Function.uncurry w) p)
    (hd_wzzz : ∀ p ∈ movingDomain s, DifferentiableAt ℝ (fun ξ ↦ partialSpace3 w ξ p.2) p.1)
    (hxz_pos : ∀ p ∈ closedMovingSlice s, 0 < partialSpace (coleHopfTransform σ w) p.1 p.2)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * coleHopfTransform σ w 0 t)
    (hx00 : coleHopfTransform σ w 0 0 = 0)
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖coleHopfTransform σ w ξ τ‖ ≤ C) ∧
      ∀ τ, 0 < τ → τ < δ → ‖partialSpace (coleHopfTransform σ w) 0 τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform σ w) 0 τ‖ ≤ C ∧
        ‖partialSpace (coleHopfTransform σ w) (s τ) τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform σ w) (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C) :
    let x := coleHopfTransform σ w; let Ψ := hodographPsiFromW σ w s
    let θ := expSourceTransformTheta m Ψ
    IsProblemP2StarSolution ε σ h L v w_m x s ∧
    IsProblemP3StarSolution ε σ h L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) ∧
    IsProblemP4StarSolution ε σ m h L v w_m θ (parametricY0FromW σ m w)
      (parametricY1FromW σ m w s) ∧
    (∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
      θ (parametricYFromW σ m w z t) t = parametricThetaFromW σ m w z t) ∧
    (∀ z t, parametricYFromW σ m w z t = expSourceCoordY m (x z t)) ∧
    (∀ t, parametricY0FromW σ m w t = expSourceBoundaryY m (reciprocalBoundaryX0 x) t) ∧
    (∀ t, parametricY1FromW σ m w s t = expSourceBoundaryY m (reciprocalBoundaryX1 x s) t) := by
  intro x Ψ θ
  rcases isProblemP1StarSolution_iff.mp hP1 with ⟨hs_pos, hs_diff, _, _, _, _, _, _⟩
  let h_sl {z t : ℝ} (ht : 0 < t) (h0 : 0 ≤ z) (h1 : z ≤ s t) :
      (z, t) ∈ closedMovingSlice s :=
    mem_closedMovingSlice_iff.mpr ⟨ht, h0, h1⟩
  let hm_slice {p : ℝ × ℝ} (hp : p ∈ movingDomain s) : p ∈ closedMovingSlice s :=
    let h := mem_movingDomain_iff.mp hp
    h_sl h.1 h.2.1.le h.2.2.le
  let hwS {t : ℝ} (ht : 0 < t) := hw_c3 (s t, t) (h_sl ht (hs_pos t ht).le le_rfl)
  let U := interior {q : ℝ × ℝ | ContDiffAt ℝ 3 (Function.uncurry w) q ∧ w q.1 q.2 ≠ 0}
  have hU_sub : closedMovingSlice s ⊆ U := fun p hp ↦ mem_interior_iff_mem_nhds.mpr
    (Filter.inter_mem ((hw_c3 p hp).eventually (by simp))
      ((hw_c3 p hp).continuousAt.eventually_ne (hw_pos p hp).ne'))
  have hU_props : ∀ q ∈ U, ContDiffAt ℝ 3 (Function.uncurry w) q ∧ w q.1 q.2 ≠ 0 ∧
      ContDiffAt ℝ 2 (Function.uncurry x) q := fun q hq ↦
    have hq' := interior_subset hq
    have hfn : Function.uncurry x =
      fun p ↦ -(2 / σ) • (Function.uncurry (partialSpace w) p / Function.uncurry w p) :=
      funext fun ⟨z, t⟩ ↦ by simp [x, coleHopfTransform_apply, smul_eq_mul]
    ⟨hq'.1, hq'.2, hfn ▸ ((cd_x_rn (n :=
      2) hq'.1).div (hq'.1.of_le (by norm_num)) hq'.2).const_smul _⟩
  have hp2 : IsProblemP2StarSolution ε σ h L v w_m x s :=
    problemP1Star_to_problemP2Star hσ.ne' hAdm hP1
    (fun z t ht h0 h1 ↦ (hw_pos _ (h_sl ht h0 h1)).ne')
      (fun p hp ↦ (hw_c3 p (hm_slice hp)).of_le (by norm_num))
    (fun p hp ↦ diff_x_cd_rn (cd_xx_rn (n := 1) (hw_c3 p (hm_slice hp))))
    (fun p hp ↦ (cd_xxx_rn (n := 0) (hw_c3 p (hm_slice hp))).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hw_c3 p hp).continuousAt.continuousWithinAt)
    (fun p hp ↦ (cd_x_rn (n := 2) (hw_c3 p hp)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hwS ht).differentiableAt (by simp)) (fun t ht ↦ diff_x_cd_rn (cd_x_rn (n :=
      2) (hwS ht)))
    (fun t ht ↦ (cd_xx_rn (n := 1) (hwS ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (cd_t_rn (n := 2) (hwS ht)).continuousAt.continuousWithinAt)
  have hbox (t₀ : ℝ) (ht₀ : 0 < t₀) :=
    hodograph_box_rn hσ ht₀ hs_pos (hs_diff t₀ ht₀).continuousAt isOpen_interior hU_sub
      hU_props hxz_pos
  have hxc {t : ℝ} (ht : 0 < t) : ContinuousOn (fun ξ ↦ x ξ t) (Icc 0 (s t)) := fun ξ hξ ↦
    ((hU_props (ξ, t) (hU_sub (h_sl ht hξ.1 hξ.2))).2.2.continuousAt.comp
      (f := fun η ↦ (η, t)) ((continuousAt_id' ξ).prodMk continuousAt_const)).continuousWithinAt
  have hxz_mono (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) : x 0 t ≤ x z t ∧
    x z t ≤ x (s t) t :=
    let hm' := strictMonoOn_of_deriv_pos (convex_Icc 0 (s t)) (hxc ht) fun ξ hξ ↦
      partialSpace_apply .. ▸ hxz_pos (ξ, t) (h_sl ht (interior_subset hξ).1 (interior_subset hξ).2)
    ⟨hm'.monotoneOn ⟨le_rfl, (hs_pos t ht).le⟩ ⟨hz0, hzs⟩ hz0, hm'.monotoneOn ⟨hz0,
      hzs⟩ ⟨(hs_pos t ht).le, le_rfl⟩ hzs⟩
  have h_z_id (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤
    s t) : hodographZFromW σ w s (x z t) t = z :=
    z_coleHopf_eq_rn (hs_pos t ht).le ⟨hz0, hzs⟩ (hxc ht) fun ξ hξ ↦
      ⟨diff_x_cd_rn (n :=
        1) (hU_props (ξ, t) (hU_sub (h_sl ht hξ.1 hξ.2))).2.2, hxz_pos (ξ, t) (h_sl ht hξ.1 hξ.2)⟩
  have h_slice_eq (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) :
      Ψ (x z t) t = (partialSpace x z t)⁻¹ ∧
        partialSpace Ψ (x z t) t = -partialSpace2 x z t / (partialSpace x z t) ^ 3 := by
    obtain ⟨W, _, hW_sub, hW_props⟩ := hbox t ht
    have hq := hW_props (x z t, t) (hW_sub ⟨hxz_mono z t ht hz0 hzs, rfl⟩)
    rw [h_z_id z t ht hz0 hzs] at hq; exact ⟨hq.2.2.2.2.2.2, hq.2.1⟩
  have hback : IsReciprocalBacklundOn σ x s Ψ := isReciprocalBacklundOn_iff.mpr
    ⟨fun z t ht h0 h1 ↦ (h_slice_eq z t ht h0 h1).1 ▸ (inv_pos.mpr (hxz_pos _ (h_sl ht h0 h1))).ne',
     fun z t ht h0 h1 ↦ by rw [(h_slice_eq z t ht h0 h1).1, one_div, inv_inv], fun z t ht h0 h1 ↦ by
      obtain ⟨hΨ0, hΨx0⟩ := h_slice_eq z t ht h0 h1
      have hx2 := (hU_props (z, t) (hU_sub (h_sl ht h0 h1))).2.2
      have h_ne : (𝓝[Ioo 0 (s t)] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo (hs_pos t ht).ne ▸ (⟨h0, h1⟩ : z ∈ Icc 0 (s t)))
      have hl := ((cd_t_rn (n := 1) hx2).continuousAt.comp (f := fun ξ ↦ (ξ, t))
        ((continuousAt_id' z).prodMk continuousAt_const)).continuousWithinAt (s := Ioo 0 (s t))
      have hr := ((((cd_xx_rn (n := 0) hx2).continuousAt.comp (f := fun ξ ↦ (ξ, t))
        ((continuousAt_id' z).prodMk continuousAt_const)).sub
        (((continuousAt_const (y := σ)).mul (hx2.continuousAt.comp (f := fun ξ ↦ (ξ, t))
        ((continuousAt_id' z).prodMk continuousAt_const))).mul
        ((cd_x_rn (n := 1) hx2).continuousAt.comp (f := fun ξ ↦ (ξ, t))
        ((continuousAt_id' z).prodMk continuousAt_const))))).continuousWithinAt (s := Ioo 0 (s t))
      have hne : partialSpace x z t ≠ 0 := (hxz_pos (z, t) (h_sl ht h0 h1)).ne'
      have h_pde : partialTime x z t =
          partialSpace2 x z t - σ * x z t * partialSpace x z t :=
        tendsto_nhds_unique hl (hr.congr' (eventually_nhdsWithin_of_forall fun ζ hζ ↦
          ((isProblemP2StarSolution_iff.mp hp2).2.2.2.1 ζ t ht hζ.1 hζ.2).symm))
      rw [h_pde, hΨ0, hΨx0]
      simp only [inv_eq_one_div]; field_simp [hne]⟩
  have hD {p : ℝ × ℝ}
    (hp : p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)) :=
    let ⟨hτ, h0, h1⟩ := mem_reciprocalDomain_iff.mp hp; let ⟨_, _, hWs, hWp⟩ := hbox p.2 hτ
    let hq := hWp p (hWs ⟨⟨(reciprocalBoundaryX0_apply .. ▸ h0).le,
      (reciprocalBoundaryX1_apply .. ▸ h1).le⟩, rfl⟩)
    (⟨hq.1, hq.2.2.1, hq.2.2.2.1⟩ : DifferentiableAt ℝ (Function.uncurry Ψ) p ∧
      ContinuousAt (Function.uncurry (partialSpace Ψ)) p ∧
        ContinuousAt (Function.uncurry (partialTime Ψ)) p)
  have hp3 := problemP2Star_to_problemP3Star hσ.ne' hAdm hwm0 hwm_cont0 hp2 hs_cont0 hx00 hback
    (fun z t ht h0 h1 ↦ (h_slice_eq z t ht h0 h1).1 ▸ inv_pos.mpr (hxz_pos _ (h_sl ht h0 h1)))
    (fun p hp ↦ (hU_props p (hU_sub (hm_slice hp))).2.2)
      (fun p hp ↦ (hU_props p (hU_sub hp)).2.2.continuousAt.continuousWithinAt)
    (fun p hp ↦ (cd_x_rn (n := 1) (hU_props p (hU_sub hp)).2.2).continuousAt.continuousWithinAt)
    (fun t ht ↦ ⟨U, isOpen_interior, fun p ⟨h1, h2⟩ ↦ hU_sub (h_sl (h2 ▸ ht) h1.1 (h2 ▸ h1.2)),
      fun q hq ↦ (hU_props q hq).2.2.continuousAt.continuousWithinAt,
      fun q hq ↦ (cd_t_rn (n := 1) (hU_props q hq).2.2).continuousAt.continuousWithinAt,
      fun q hq ↦ ((hU_props q hq).2.2.differentiableAt (by simp)).comp (f := fun τ ↦ (q.1, τ))
        q.2 ((differentiableAt_const q.1).prodMk differentiableAt_id)⟩)
    (fun t ht ↦ (hU_props (s t,
      t) (hU_sub (h_sl ht (hs_pos t ht).le le_rfl))).2.2.differentiableAt (by simp))
    hx_cont0 hx_s_cont0 hx_bound0 (fun _ hp ↦ (hD hp).1) (fun _ hp ↦ (hD hp).2.1.continuousWithinAt)
    (fun _ hp ↦ (hD hp).2.2.continuousWithinAt) (fun ⟨ξ, τ⟩ hp ↦ by
      obtain ⟨hτ, h0, h1⟩ := mem_reciprocalDomain_iff.mp hp
      rw [reciprocalBoundaryX0_apply] at h0; rw [reciprocalBoundaryX1_apply] at h1
      obtain ⟨_, hWo, hWs, hWp⟩ := hbox τ hτ; have hm_W := hWs ⟨⟨h0.le, h1.le⟩, rfl⟩
      have hq := hWp (ξ, τ) hm_W; have hmov := hq.2.2.2.2.2.1 h0 h1 hτ; have hwq :=
        hU_props _ (hU_sub (hm_slice hmov))
      exact ((((diff_xx_ch_rn (σ := σ) hwq.1 hwq.2.1 (hd_wzzz _ hmov)).comp ξ hq.2.2.2.2.1).neg).div
        (((diff_x_cd_rn (cd_x_rn (n := 1) hwq.2.2)).comp ξ hq.2.2.2.2.1).pow 3)
        (pow_ne_zero 3 (hxz_pos _ (hm_slice hmov)).ne')).congr_of_eventuallyEq
        ((((continuousAt_id' ξ).prodMk continuousAt_const).tendsto.eventually
          (hWo.mem_nhds hm_W)).mono fun ξ' hξ' ↦ (hWp (ξ', τ) hξ').2.1))
    (fun t ht ↦ by
      obtain ⟨_, _, hWs, hWp⟩ := hbox t ht; have hx_le :=
        (hxz_mono 0 t ht le_rfl (hs_pos t ht).le).2
      rw [reciprocalBoundaryX0_apply, reciprocalBoundaryX1_apply]
      exact ⟨(hWp (x 0 t, t) (hWs ⟨⟨le_rfl, hx_le⟩, rfl⟩)).1.comp (f := fun ξ ↦ (ξ, t))
          (x 0 t) (differentiableAt_id.prodMk (differentiableAt_const t)),
        (hWp (x (s t) t, t) (hWs ⟨⟨hx_le, le_rfl⟩, rfl⟩)).1.comp (f := fun ξ ↦ (ξ, t))
          (x (s t) t) (differentiableAt_id.prodMk (differentiableAt_const t))⟩)
  have hp4 := problemP3Star_to_problemP4Star hm hp3 fun t ht ↦
    (reciprocalBoundaryX0_apply x t).symm ▸ hX0_dom t ht
  rw [show expSourceBoundaryY m (reciprocalBoundaryX0 x) = parametricY0FromW σ m w from
      funext fun t ↦ expSourceBoundaryY_X0_eq_parametricY0FromW σ m w t,
    show expSourceBoundaryY m (reciprocalBoundaryX1 x s) = parametricY1FromW σ m w s from
      funext fun t ↦ expSourceBoundaryY_X1_eq_parametricY1FromW σ m w s t] at hp4
  refine ⟨hp2, hp3, hp4, fun z t ht h0 h1 ↦ expSourceTransformTheta_parametricYFromW hσ.ne' hm.ne'
      (hw_pos _ (h_sl ht h0 h1)).ne' ?_ (by
        dsimp [Ψ]; rw [hodographPsiFromW_apply, h_z_id z t ht h0 h1]),
    fun z t ↦ (expSourceCoordY_coleHopfTransform σ m w z t).symm,
    fun t ↦ (expSourceBoundaryY_X0_eq_parametricY0FromW σ m w t).symm,
    fun t ↦ (expSourceBoundaryY_X1_eq_parametricY1FromW σ m w s t).symm⟩
  have h0' : 0 < 1 + m * x 0 t := hX0_dom t ht; have hle := (hxz_mono z t ht h0 h1).1
  have hpos' : 0 < 1 + m * x z t := by nlinarith
  dsimp [x] at hpos'; rw [coleHopfTransform_apply] at hpos'; convert hpos' using 1; ring

/-- **Theorem 2.12** (`\label{sol.1}`, `main.tex:602-616`): chains `(P_1^*) → (P_2^*) → (P_3^*) →
(P_4^*)` via `problemP1Star_to_problemP2Star`, `problemP2Star_to_problemP3Star`,
`problemP3Star_to_problemP4Star`, and `hodographPsiFromW`, yielding (19)–(20). -/
theorem theorem_2_12_parametric_sol_robin_neumann {ε σ m : ℝ} {h L v w_m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hσ : 0 < σ) (hm : 0 < m)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0) (hP1 : IsProblemP1StarSolution ε h L v w_m w s)
    (hs_cont0 : ContinuousWithinAt s (Ici 0) 0) (hw_pos : ∀ p ∈ closedMovingSlice s, 0 < w p.1 p.2)
    (hw_c3 : ∀ p ∈ closedMovingSlice s, ContDiffAt ℝ 3 (Function.uncurry w) p)
    (hd_wzzz : ∀ p ∈ movingDomain s, DifferentiableAt ℝ (fun ξ ↦ partialSpace3 w ξ p.2) p.1)
    (hxz_pos : ∀ p ∈ closedMovingSlice s, 0 < partialSpace (coleHopfTransform σ w) p.1 p.2)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * coleHopfTransform σ w 0 t)
    (hx00 : coleHopfTransform σ w 0 0 = 0)
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖coleHopfTransform σ w ξ τ‖ ≤ C) ∧
      ∀ τ, 0 < τ → τ < δ → ‖partialSpace (coleHopfTransform σ w) 0 τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform σ w) 0 τ‖ ≤ C ∧
        ‖partialSpace (coleHopfTransform σ w) (s τ) τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform σ w) (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C) :
    let x := coleHopfTransform σ w; let Ψ := hodographPsiFromW σ w s
    let θ := expSourceTransformTheta m Ψ
    IsProblemP4StarSolution ε σ m h L v w_m θ (parametricY0FromW σ m w)
      (parametricY1FromW σ m w s) ∧
    (∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
      θ (parametricYFromW σ m w z t) t = parametricThetaFromW σ m w z t) ∧
    (∀ z t, parametricYFromW σ m w z t = expSourceCoordY m (x z t)) ∧
    (∀ t, parametricY0FromW σ m w t = expSourceBoundaryY m (reciprocalBoundaryX0 x) t) ∧
    (∀ t, parametricY1FromW σ m w s t = expSourceBoundaryY m (reciprocalBoundaryX1 x s) t) :=
  let ⟨_, _, hp4, h19, hz, h0, h1⟩ :=
    p1_to_p4_star_chain hσ hm hAdm hwm0 hwm_cont0 hP1 hs_cont0 hw_pos hw_c3 hd_wzzz hxz_pos
      hX0_dom hx00 hx_cont0 hx_s_cont0 hx_bound0
  ⟨hp4, h19, hz, h0, h1⟩

/-- Full chain `(P_1^*) → (P_2^*) → (P_3^*) → (P_4^*)` exposing all three intermediate
solutions produced by `theorem_2_12_parametric_sol_robin_neumann`. -/
theorem problemP1Star_to_P2Star_P3Star_P4Star {ε σ m : ℝ} {h L v w_m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hσ : 0 < σ) (hm : 0 < m)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0) (hP1 : IsProblemP1StarSolution ε h L v w_m w s)
    (hs_cont0 : ContinuousWithinAt s (Ici 0) 0) (hw_pos : ∀ p ∈ closedMovingSlice s, 0 < w p.1 p.2)
    (hw_c3 : ∀ p ∈ closedMovingSlice s, ContDiffAt ℝ 3 (Function.uncurry w) p)
    (hd_wzzz : ∀ p ∈ movingDomain s, DifferentiableAt ℝ (fun ξ ↦ partialSpace3 w ξ p.2) p.1)
    (hxz_pos : ∀ p ∈ closedMovingSlice s, 0 < partialSpace (coleHopfTransform σ w) p.1 p.2)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * coleHopfTransform σ w 0 t)
    (hx00 : coleHopfTransform σ w 0 0 = 0)
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖coleHopfTransform σ w ξ τ‖ ≤ C) ∧
      ∀ τ, 0 < τ → τ < δ → ‖partialSpace (coleHopfTransform σ w) 0 τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform σ w) 0 τ‖ ≤ C ∧
        ‖partialSpace (coleHopfTransform σ w) (s τ) τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform σ w) (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C) :
    let x := coleHopfTransform σ w; let Ψ := hodographPsiFromW σ w s
    let θ := expSourceTransformTheta m Ψ
    IsProblemP2StarSolution ε σ h L v w_m x s ∧
    IsProblemP3StarSolution ε σ h L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) ∧
    IsProblemP4StarSolution ε σ m h L v w_m θ (parametricY0FromW σ m w)
      (parametricY1FromW σ m w s) :=
  let ⟨hp2, hp3, hp4, _⟩ :=
    p1_to_p4_star_chain hσ hm hAdm hwm0 hwm_cont0 hP1 hs_cont0 hw_pos hw_c3 hd_wzzz hxz_pos
      hX0_dom hx00 hx_cont0 hx_s_cont0 hx_bound0
  ⟨hp2, hp3, hp4⟩

/-- Open-neighborhood regularity and slice derivative formulas for the hodograph reciprocal field
`hodographPsiFromW σ w s` on an open neighborhood of the closed reciprocal slice. -/
theorem hodographPsi_open_reg_of_w {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hσ : 0 < σ) (hs_pos : ∀ t, 0 < t → 0 < s t)
    (hs_diff : ∀ t, 0 < t → DifferentiableAt ℝ s t)
    (hw_pos : ∀ p ∈ closedMovingSlice s, 0 < w p.1 p.2)
    (hw_c3 : ∀ p ∈ closedMovingSlice s, ContDiffAt ℝ 3 (Function.uncurry w) p)
    (hxz_pos : ∀ p ∈ closedMovingSlice s, 0 < partialSpace (coleHopfTransform σ w) p.1 p.2) :
    let x := coleHopfTransform σ w; let Ψ := hodographPsiFromW σ w s
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      (∀ x' t, 0 < t → reciprocalBoundaryX0 x t ≤ x' → x' ≤ reciprocalBoundaryX1 x s t →
        (x', t) ∈ U) ∧
      ContinuousOn (Function.uncurry Ψ) U ∧
      ContinuousOn (Function.uncurry (partialSpace Ψ)) U ∧
      (∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ Ψ ξ q.2) q.1) ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
        Ψ (x z t) t = (partialSpace x z t)⁻¹ ∧
        partialSpace Ψ (x z t) t = -partialSpace2 x z t / (partialSpace x z t) ^ 3) := by
  intro x Ψ
  let h_sl {z t : ℝ} (ht : 0 < t) (h0 : 0 ≤ z) (h1 : z ≤ s t) :
      (z, t) ∈ closedMovingSlice s := mem_closedMovingSlice_iff.mpr ⟨ht, h0, h1⟩
  let U₀ := interior {q : ℝ × ℝ | ContDiffAt ℝ 3 (Function.uncurry w) q ∧ w q.1 q.2 ≠ 0}
  have hU₀_sub : closedMovingSlice s ⊆ U₀ := fun p hp ↦ mem_interior_iff_mem_nhds.mpr
    (Filter.inter_mem ((hw_c3 p hp).eventually (by simp))
      ((hw_c3 p hp).continuousAt.eventually_ne (hw_pos p hp).ne'))
  have hU₀_props : ∀ q ∈ U₀, ContDiffAt ℝ 3 (Function.uncurry w) q ∧ w q.1 q.2 ≠ 0 ∧
      ContDiffAt ℝ 2 (Function.uncurry x) q := fun q hq ↦
    have hq' := interior_subset hq
    have hfn : Function.uncurry x =
      fun p ↦ -(2 / σ) • (Function.uncurry (partialSpace w) p / Function.uncurry w p) :=
      funext fun ⟨z, t⟩ ↦ by simp [x, coleHopfTransform_apply, smul_eq_mul]
    ⟨hq'.1, hq'.2, hfn ▸ ((cd_x_rn (n := 2) hq'.1).div (hq'.1.of_le (by norm_num))
      hq'.2).const_smul _⟩
  let hbox (t₀ : {t : ℝ // 0 < t}) := hodograph_box_rn hσ t₀.2 hs_pos
    (hs_diff t₀.1 t₀.2).continuousAt isOpen_interior hU₀_sub hU₀_props hxz_pos
  let W (t₀ : {t : ℝ // 0 < t}) : Set (ℝ × ℝ) := (hbox t₀).choose
  let U : Set (ℝ × ℝ) := ⋃ t₀, W t₀
  have hxc {t : ℝ} (ht : 0 < t) : ContinuousOn (fun ξ ↦ x ξ t) (Icc 0 (s t)) := fun ξ hξ ↦
    ((hU₀_props (ξ, t) (hU₀_sub (h_sl ht hξ.1 hξ.2))).2.2.continuousAt.comp
      (f := fun η ↦ (η, t)) ((continuousAt_id' ξ).prodMk continuousAt_const)).continuousWithinAt
  have hxz_mono (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) :
      x 0 t ≤ x z t ∧ x z t ≤ x (s t) t :=
    let hm' := strictMonoOn_of_deriv_pos (convex_Icc 0 (s t)) (hxc ht) fun ξ hξ ↦
      partialSpace_apply .. ▸ hxz_pos (ξ, t) (h_sl ht (interior_subset hξ).1 (interior_subset hξ).2)
    ⟨hm'.monotoneOn ⟨le_rfl, (hs_pos t ht).le⟩ ⟨hz0, hzs⟩ hz0,
      hm'.monotoneOn ⟨hz0, hzs⟩ ⟨(hs_pos t ht).le, le_rfl⟩ hzs⟩
  have h_z_id (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) :
      hodographZFromW σ w s (x z t) t = z :=
    z_coleHopf_eq_rn (hs_pos t ht).le ⟨hz0, hzs⟩ (hxc ht) fun ξ hξ ↦
      ⟨diff_x_cd_rn (n := 1) (hU₀_props (ξ, t) (hU₀_sub (h_sl ht hξ.1 hξ.2))).2.2,
        hxz_pos (ξ, t) (h_sl ht hξ.1 hξ.2)⟩
  refine ⟨U, isOpen_iUnion fun t₀ ↦ (hbox t₀).choose_spec.1, fun x' t ht h0 h1 ↦ ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun z t ht hz0 hzs ↦ ?_⟩
  · rw [reciprocalBoundaryX0_apply] at h0; rw [reciprocalBoundaryX1_apply] at h1
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, (hbox ⟨t, ht⟩).choose_spec.2.1 ⟨⟨h0, h1⟩, rfl⟩⟩
  · obtain ⟨t₀, ht₀⟩ := mem_iUnion.mp hq
    exact ((hbox t₀).choose_spec.2.2 q ht₀).1.continuousAt.continuousWithinAt
  · obtain ⟨t₀, ht₀⟩ := mem_iUnion.mp hq
    exact ((hbox t₀).choose_spec.2.2 q ht₀).2.2.1.continuousWithinAt
  · obtain ⟨t₀, ht₀⟩ := mem_iUnion.mp hq
    exact ((hbox t₀).choose_spec.2.2 q ht₀).1.comp (f := fun ξ ↦ (ξ, q.2)) q.1
      (differentiableAt_id.prodMk (differentiableAt_const q.2))
  · have hq := (hbox ⟨t, ht⟩).choose_spec.2.2 (x z t, t)
      ((hbox ⟨t, ht⟩).choose_spec.2.1 ⟨hxz_mono z t ht hz0 hzs, rfl⟩)
    rw [h_z_id z t ht hz0 hzs] at hq
    exact ⟨hq.2.2.2.2.2.2, hq.2.1⟩

private def errataW (z t : ℝ) : ℝ :=
  10 + Real.exp (-t) * Real.cos z + Real.exp (-4 * t) * Real.sin (2 * z) -
    2 * Real.exp (-t) * Real.sin z
private def errataS (t : ℝ) : ℝ := (1 - Real.exp (-t)) / 4
private def errataV (t : ℝ) : ℝ := 10 + 3 * Real.exp (-t) - 2 * Real.exp (-4 * t)
private def errataWm (t : ℝ) : ℝ := errataW (errataS t) t
private def errataL (t : ℝ) : ℝ := 4 * (Real.sin (errataS t) + 2 * Real.cos (errataS t) -
  2 * Real.exp (-3 * t) * Real.cos (2 * errataS t))

private theorem errataS_props (t : ℝ) : (0 < t → 0 < errataS t) ∧ errataS t < 1 / 4 ∧
    HasDerivAt errataS ((1 / 4 : ℝ) * Real.exp (-t)) t :=
  ⟨fun ht ↦ by dsimp [errataS]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)],
   by dsimp [errataS]; linarith [Real.exp_pos (-t)],
   (((hasDerivAt_const t 1).sub ((Real.hasDerivAt_exp (-t)).comp t
     (hasDerivAt_neg t))).div_const 4).congr_deriv (by ring)⟩

private theorem errataW_c4 : ContDiff ℝ 4 (Function.uncurry errataW) := by
  change ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ 10 + Real.exp (-p.2) * Real.cos p.1 +
    Real.exp (-4 * p.2) * Real.sin (2 * p.1) - 2 * Real.exp (-p.2) * Real.sin p.1)
  have he1 : ContDiff ℝ 4 fun p : ℝ × ℝ ↦ Real.exp (-p.2) :=
    Real.contDiff_exp.comp contDiff_snd.neg
  have he4 : ContDiff ℝ 4 fun p : ℝ × ℝ ↦ Real.exp (-4 * p.2) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  exact ((contDiff_const.add (he1.mul (Real.contDiff_cos.comp contDiff_fst))).add
    (he4.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)))).sub
    ((contDiff_const.mul he1).mul (Real.contDiff_sin.comp contDiff_fst))

private theorem errataW_derivs (z t : ℝ) :
    HasDerivAt (fun ξ ↦ errataW ξ t) (-Real.exp (-t) * Real.sin z +
      2 * Real.exp (-4 * t) * Real.cos (2 * z) - 2 * Real.exp (-t) * Real.cos z) z ∧
    HasDerivAt (fun ξ ↦ partialSpace errataW ξ t) (-Real.exp (-t) * Real.cos z -
      4 * Real.exp (-4 * t) * Real.sin (2 * z) + 2 * Real.exp (-t) * Real.sin z) z ∧
    HasDerivAt (fun τ ↦ errataW z τ) (-Real.exp (-t) * Real.cos z -
      4 * Real.exp (-4 * t) * Real.sin (2 * z) + 2 * Real.exp (-t) * Real.sin z) t ∧
    HasDerivAt (fun τ ↦ partialSpace errataW z τ) (Real.exp (-t) * Real.sin z -
      8 * Real.exp (-4 * t) * Real.cos (2 * z) + 2 * Real.exp (-t) * Real.cos z) t := by
  have hdx (ξ τ : ℝ) : HasDerivAt (fun η ↦ errataW η τ) (-Real.exp (-τ) * Real.sin ξ +
      2 * Real.exp (-4 * τ) * Real.cos (2 * ξ) - 2 * Real.exp (-τ) * Real.cos ξ) ξ :=
    ((((hasDerivAt_const ξ 10).add ((Real.hasDerivAt_cos ξ).const_mul (Real.exp (-τ)))).add
      (((Real.hasDerivAt_sin (2 * ξ)).comp ξ ((hasDerivAt_id' ξ).const_mul 2)).const_mul
        (Real.exp (-4 * τ)))).sub ((Real.hasDerivAt_sin ξ).const_mul
        (2 * Real.exp (-τ)))).congr_deriv (by ring)
  have hps (ξ τ : ℝ) : partialSpace errataW ξ τ = -Real.exp (-τ) * Real.sin ξ +
      2 * Real.exp (-4 * τ) * Real.cos (2 * ξ) - 2 * Real.exp (-τ) * Real.cos ξ :=
    partialSpace_apply .. ▸ (hdx ξ τ).deriv
  have he (a : ℝ) : HasDerivAt (fun u ↦ Real.exp (a * u)) (a * Real.exp (a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
  have h1 : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-t)) t := by simpa using he (-1)
  refine ⟨hdx z t, ?_, ?_, ?_⟩
  · rw [show (fun ξ ↦ partialSpace errataW ξ t) = _ from funext fun ξ ↦ hps ξ t]
    exact ((((Real.hasDerivAt_sin z).const_mul (-Real.exp (-t))).add (((Real.hasDerivAt_cos
      (2 * z)).comp z ((hasDerivAt_id' z).const_mul 2)).const_mul (2 * Real.exp (-4 * t)))).sub
      ((Real.hasDerivAt_cos z).const_mul (2 * Real.exp (-t)))).congr_deriv (by ring)
  · dsimp [errataW]; convert ((((hasDerivAt_const t 10).add (h1.mul_const (Real.cos z))).add
      ((he (-4)).mul_const (Real.sin (2 * z)))).sub
      ((h1.const_mul 2).mul_const (Real.sin z))) using 1; ring
  · rw [show (fun τ ↦ partialSpace errataW z τ) = _ from funext fun τ ↦ hps z τ]
    convert (((h1.neg.mul_const (Real.sin z)).add (((he (-4)).const_mul 2).mul_const
      (Real.cos (2 * z)))).sub ((h1.const_mul 2).mul_const (Real.cos z))) using 1; ring

private theorem errataWz_eq (z t : ℝ) : partialSpace errataW z t = -Real.exp (-t) * Real.sin z +
    2 * Real.exp (-4 * t) * Real.cos (2 * z) - 2 * Real.exp (-t) * Real.cos z :=
  partialSpace_apply .. ▸ (errataW_derivs z t).1.deriv

private theorem errataWzz_eq (z t : ℝ) : partialSpace2 errataW z t = -Real.exp (-t) * Real.cos z -
    4 * Real.exp (-4 * t) * Real.sin (2 * z) + 2 * Real.exp (-t) * Real.sin z := by
  rw [← partialSpace_partialSpace, partialSpace_apply, (errataW_derivs z t).2.1.deriv]

private theorem errataW_pos_band {z t : ℝ} (ht : -(1 / 10 : ℝ) < t) : 2 ≤ errataW z t := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 1) one_pos
    norm_num at h; exact h
  have he1 := (Real.exp_le_exp.mpr (by linarith : -t ≤ 1 / 2)).trans hexp
  have he4 := (Real.exp_le_exp.mpr (by linarith : -4 * t ≤ 1 / 2)).trans hexp
  have := abs_le.mp (Real.abs_cos_le_one z); have := abs_le.mp (Real.abs_sin_le_one (2 * z))
  have := abs_le.mp (Real.abs_sin_le_one z)
  dsimp [errataW]; nlinarith [Real.exp_pos (-t), Real.exp_pos (-4 * t)]

private theorem errata_hAdm_hP1 :
    IsAdmissibleStefanCoeffs errataL errataV errataWm ∧ 0 < errataWm 0 ∧
      IsProblemP1StarSolution 1 (fun _ ↦ 1) errataL errataV errataWm errataW errataS := by
  have hpi2 : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hL_pos {t : ℝ} (ht : 0 < t) : 0 < errataL t := by
    have hst := (errataS_props t).1 ht; have hslt := (errataS_props t).2.1
    have hsin := Real.sin_pos_of_pos_of_lt_pi hst (by linarith)
    have := Real.strictAntiOn_cos (⟨hst.le, by linarith⟩ : errataS t ∈ Icc 0 Real.pi)
      (⟨by linarith, by linarith⟩ : 2 * errataS t ∈ Icc 0 Real.pi) (by linarith)
    have := Real.cos_pos_of_mem_Ioo (x := 2 * errataS t) ⟨by linarith, by linarith⟩
    have := Real.exp_lt_one_iff.mpr (by linarith : -3 * t < 0); dsimp [errataL]; nlinarith
  have he1t : Continuous fun t : ℝ ↦ Real.exp (-t) := Real.continuous_exp.comp continuous_neg
  have he3t : Continuous fun t : ℝ ↦ Real.exp (-3 * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have he4t : Continuous fun t : ℝ ↦ Real.exp (-4 * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hSc : Continuous errataS := by
    rw [show errataS = fun t ↦ (1 - Real.exp (-t)) / 4 from rfl]
    exact (continuous_const.sub he1t).div_const 4
  have hAdm : IsAdmissibleStefanCoeffs errataL errataV errataWm := isAdmissibleStefanCoeffs_iff.mpr
    ⟨by
        rw [show errataL = fun t ↦ 4 * (Real.sin (errataS t) + 2 * Real.cos (errataS t) -
          2 * Real.exp (-3 * t) * Real.cos (2 * errataS t)) from rfl]
        exact (continuous_const.mul (((Real.continuous_sin.comp hSc).add
          (continuous_const.mul (Real.continuous_cos.comp hSc))).sub
          ((continuous_const.mul he3t).mul
            (Real.continuous_cos.comp (continuous_const.mul hSc))))).continuousOn,
      by
        rw [show errataV = fun t ↦ 10 + 3 * Real.exp (-t) - 2 * Real.exp (-4 * t) from rfl]
        exact ((continuous_const.add (continuous_const.mul he1t)).sub
          (continuous_const.mul he4t)).continuousOn,
      fun _ ↦ hL_pos, fun t _ ↦ (errataW_c4.differentiable (by norm_num)).differentiableAt.comp t
        ((errataS_props t).2.2.differentiableAt.prodMk differentiableAt_id), fun t ht ↦
      ⟨by dsimp [errataWm]; linarith [errataW_pos_band (z := errataS t) (t := t) (by linarith)], by
        have hst := (errataS_props t).1 ht; have hslt := (errataS_props t).2.1
        have hs := Real.sin_pos_of_pos_of_lt_pi hst (by linarith)
        have hc := Real.cos_pos_of_mem_Ioo (x := errataS t) ⟨by linarith, by linarith⟩
        have he := Real.exp_lt_one_iff.mpr (by linarith : -3 * t < 0)
        have hce : Real.exp (-3 * t) * Real.cos (errataS t) ≤ 1 := by
          simpa only [mul_one] using mul_le_mul he.le (Real.cos_le_one _) hc.le zero_le_one
        have : Real.exp (-3 * t) * Real.sin (2 * errataS t) ≤ 2 * Real.sin (errataS t) := by
          rw [Real.sin_two_mul, show Real.exp (-3 * t) * (2 * Real.sin (errataS t) *
            Real.cos (errataS t)) = 2 * Real.sin (errataS t) * (Real.exp (-3 * t) *
            Real.cos (errataS t)) by ring]; nlinarith
        have h_eq : errataV t - errataWm t = Real.exp (-t) * (3 - Real.cos (errataS t) -
            2 * Real.exp (-3 * t) + 2 * Real.sin (errataS t) -
            Real.exp (-3 * t) * Real.sin (2 * errataS t)) := by
          dsimp [errataV, errataWm, errataW]
          rw [show Real.exp (-4 * t) = Real.exp (-t) * Real.exp (-3 * t) by
            rw [← Real.exp_add]; ring_nf]; ring
        linarith [mul_pos (Real.exp_pos (-t)) (show 0 < 3 - Real.cos (errataS t) -
          2 * Real.exp (-3 * t) + 2 * Real.sin (errataS t) -
          Real.exp (-3 * t) * Real.sin (2 * errataS t) by linarith [Real.cos_le_one (errataS t)])]⟩,
      by dsimp [errataV, errataWm, errataW, errataS]; norm_num⟩
  have hwt (z t : ℝ) : partialTime errataW z t = -Real.exp (-t) * Real.cos z -
      4 * Real.exp (-4 * t) * Real.sin (2 * z) + 2 * Real.exp (-t) * Real.sin z :=
    partialTime_apply .. ▸ (errataW_derivs z t).2.2.1.deriv
  have he1p : Continuous fun p : ℝ × ℝ ↦ Real.exp (-p.2) :=
    Real.continuous_exp.comp continuous_snd.neg
  have he4p : Continuous fun p : ℝ × ℝ ↦ Real.exp (-4 * p.2) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  have h_par_c : Continuous fun p : ℝ × ℝ ↦ -Real.exp (-p.2) * Real.cos p.1 -
      4 * Real.exp (-4 * p.2) * Real.sin (2 * p.1) + 2 * Real.exp (-p.2) * Real.sin p.1 :=
    ((he1p.neg.mul (Real.continuous_cos.comp continuous_fst)).sub
      ((continuous_const.mul he4p).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_fst)))).add
      ((continuous_const.mul he1p).mul (Real.continuous_sin.comp continuous_fst))
  refine ⟨hAdm, by dsimp [errataWm, errataW, errataS]; norm_num, isProblemP1StarSolution_iff.mpr
    ⟨fun t ↦ (errataS_props t).1, fun t _ ↦ (errataS_props t).2.2.differentiableAt,
      isClassicalHeatRegOn_iff.mpr ⟨errataW_c4.continuous.continuousOn,
        by
          rw [show Function.uncurry (partialSpace errataW) = fun p : ℝ × ℝ ↦ -Real.exp (-p.2) *
            Real.sin p.1 + 2 * Real.exp (-4 * p.2) * Real.cos (2 * p.1) - 2 * Real.exp (-p.2) *
            Real.cos p.1 from funext fun ⟨z, t⟩ ↦ errataWz_eq z t]
          exact (((he1p.neg.mul (Real.continuous_sin.comp continuous_fst)).add
            ((continuous_const.mul he4p).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))).sub
            ((continuous_const.mul he1p).mul
              (Real.continuous_cos.comp continuous_fst))).continuousOn,
        by
          rw [show Function.uncurry (partialTime errataW) = fun p : ℝ × ℝ ↦ -Real.exp (-p.2) *
            Real.cos p.1 - 4 * Real.exp (-4 * p.2) * Real.sin (2 * p.1) + 2 * Real.exp (-p.2) *
            Real.sin p.1 from funext fun ⟨z, t⟩ ↦ hwt z t]
          exact h_par_c.continuousOn,
        by
          rw [show Function.uncurry (partialSpace2 errataW) = fun p : ℝ × ℝ ↦ -Real.exp (-p.2) *
            Real.cos p.1 - 4 * Real.exp (-4 * p.2) * Real.sin (2 * p.1) + 2 * Real.exp (-p.2) *
            Real.sin p.1 from funext fun ⟨z, t⟩ ↦ errataWzz_eq z t]
          exact h_par_c.continuousOn,
        fun p _ ↦ ⟨(errataW_derivs p.1 p.2).1.differentiableAt,
          (errataW_derivs p.1 p.2).2.2.1.differentiableAt,
          (errataW_derivs p.1 p.2).2.1.differentiableAt⟩⟩,
      fun z t _ _ _ ↦ by rw [errataWzz_eq, hwt],
      fun t _ ↦ ⟨(errataW_derivs (errataS t) t).1.differentiableAt, by
        rw [errataWz_eq, (errataS_props t).2.2.deriv]; dsimp [errataL]
        rw [show Real.exp (-4 * t) = Real.exp (-t) * Real.exp (-3 * t) by
          rw [← Real.exp_add]; ring_nf]; ring⟩,
      fun _ _ ↦ rfl, fun t _ ↦ ⟨(errataW_derivs 0 t).1.differentiableAt, by
        rw [errataWz_eq]; dsimp [errataV, errataW]; simp; ring⟩, by dsimp [errataS]; norm_num⟩⟩

private theorem errata_hxz_pos {z t : ℝ} (ht0 : 0 ≤ t) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 4) :
    0 < partialSpace (coleHopfTransform 1 errataW) z t := by
  have hpi2 : (1 / 2 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hwp := errataW_pos_band (z := z) (t := t) (by linarith)
  have := Real.strictAntiOn_cos.antitoneOn (⟨hz0, by linarith⟩ : z ∈ Icc 0 Real.pi)
    (⟨by norm_num, by linarith⟩ : (1 / 4 : ℝ) ∈ Icc 0 Real.pi) hz1
  have : (15 / 16 : ℝ) ≤ Real.cos (1 / 4 : ℝ) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ)); norm_num at h; linarith
  have := (Real.sin_le hz0).trans hz1
  have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : 2 * z ≤ Real.pi)
  have hwzz : partialSpace2 errataW z t < 0 := by
    rw [errataWzz_eq]; nlinarith [Real.exp_pos (-t), Real.exp_pos (-4 * t)]
  rw [partialSpace_coleHopfTransform (errataW_derivs z t).1.differentiableAt
    (errataW_derivs z t).2.1.differentiableAt (by linarith)]
  exact mul_pos_of_neg_of_neg (by norm_num) (div_neg_of_neg_of_pos
    (by nlinarith [sq_nonneg (partialSpace errataW z t)]) (sq_pos_of_pos (by linarith)))

private theorem errata_hx_eq0 (τ : ℝ) :
    coleHopfTransform 1 errataW 0 τ =
      4 * (Real.exp (-τ) - Real.exp (-4 * τ)) / (10 + Real.exp (-τ)) := by
  rw [coleHopfTransform_apply, errataWz_eq]; dsimp [errataW]; simp; ring

private theorem errata_hbd_all (ξ τ : ℝ) (hτ : 0 < τ) :
    ‖coleHopfTransform 1 errataW ξ τ‖ ≤ 100 ∧
      ‖partialSpace (coleHopfTransform 1 errataW) ξ τ‖ ≤ 100 ∧
      ‖partialTime (coleHopfTransform 1 errataW) ξ τ‖ ≤ 100 := by
  have hwp := errataW_pos_band (z := ξ) (t := τ) (by linarith)
  have hb {k u : ℝ} (hk : 0 ≤ k) (hu : |u| ≤ 1) :
      -1 ≤ Real.exp (-k * τ) * u ∧ Real.exp (-k * τ) * u ≤ 1 :=
    abs_le.mp <| by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      simpa only [one_mul] using mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
        hu (abs_nonneg _) zero_le_one
  have h1a := hb (k := 1) one_pos.le (Real.abs_sin_le_one ξ)
  have h1b := hb (k := 1) one_pos.le (Real.abs_cos_le_one ξ)
  have h2a := hb (k := 4) (by norm_num) (Real.abs_sin_le_one (2 * ξ))
  have h2b := hb (k := 4) (by norm_num) (Real.abs_cos_le_one (2 * ξ))
  simp only [neg_mul, one_mul] at h1a h1b
  have hdiv (a M : ℝ) (ha : |a| ≤ M) : |a / errataW ξ τ| ≤ M / 2 := by
    rw [abs_div, abs_of_pos (show 0 < errataW ξ τ by linarith),
      div_le_div_iff₀ (by linarith) two_pos]
    nlinarith [le_trans (abs_nonneg a) ha, hwp]
  have h1 := hdiv (partialSpace errataW ξ τ) 5 (by
    rw [errataWz_eq, abs_le]; constructor <;> linarith)
  have h2 := hdiv (partialSpace2 errataW ξ τ) 7 (by
    rw [errataWzz_eq, abs_le]; constructor <;> linarith)
  have h3 := hdiv (partialTime errataW ξ τ) 7 (by
    rw [partialTime_apply, (errataW_derivs ξ τ).2.2.1.deriv, abs_le]
    constructor <;> linarith)
  have h4 := hdiv (partialTime (partialSpace errataW) ξ τ) 11 (by
    rw [partialTime_apply, (errataW_derivs ξ τ).2.2.2.deriv, abs_le]
    constructor <;> linarith)
  have hsq {a b A B : ℝ} (ha : |a / errataW ξ τ| ≤ A) (hb' : |b / errataW ξ τ| ≤ B) :
      |a * b / (errataW ξ τ) ^ 2| ≤ A * B := by
    rw [show a * b / (errataW ξ τ) ^ 2 = (a / errataW ξ τ) * (b / errataW ξ τ) by ring, abs_mul]
    exact mul_le_mul ha hb' (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  refine ⟨by
      rw [Real.norm_eq_abs, coleHopfTransform_apply, abs_mul, abs_neg, abs_div,
        abs_of_pos two_pos, abs_of_pos one_pos, div_one]
      linarith,
    by
      rw [Real.norm_eq_abs, ch_partialSpace_rn 1 errataW ξ τ (by linarith)
          (errataW_derivs ξ τ).1.differentiableAt (errataW_derivs ξ τ).2.1.differentiableAt,
        abs_mul, abs_neg, abs_div, abs_of_pos two_pos, abs_of_pos one_pos, div_one]
      have := abs_sub (partialSpace2 errataW ξ τ / errataW ξ τ)
        ((partialSpace errataW ξ τ) ^ 2 / (errataW ξ τ) ^ 2)
      have := hsq h1 h1; rw [← sq] at this; linarith,
    by
      rw [Real.norm_eq_abs, ch_partialTime_rn 1 errataW ξ τ (by linarith)
          (errataW_derivs ξ τ).2.2.1.differentiableAt (errataW_derivs ξ τ).2.2.2.differentiableAt,
        abs_mul, abs_neg, abs_div, abs_of_pos two_pos, abs_of_pos one_pos, div_one]
      have := abs_sub (partialTime (partialSpace errataW) ξ τ / errataW ξ τ)
        (partialSpace errataW ξ τ * partialTime errataW ξ τ / (errataW ξ τ) ^ 2)
      have := hsq h1 h3; linarith⟩

private theorem errata_hxs_c :
    ContinuousWithinAt errataWm (Ici 0) 0 ∧
      ContinuousWithinAt (fun τ ↦ coleHopfTransform 1 errataW (errataS τ) τ) (Ici 0) 0 := by
  have he1 : Continuous fun t : ℝ ↦ Real.exp (-t) := Real.continuous_exp.comp continuous_neg
  have he4 : Continuous fun t : ℝ ↦ Real.exp (-4 * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hs_c : Continuous errataS := by
    rw [show errataS = fun t ↦ (1 - Real.exp (-t)) / 4 from rfl]
    exact (continuous_const.sub he1).div_const 4
  have hps_c : Continuous fun τ ↦ partialSpace errataW (errataS τ) τ := by
    rw [show (fun τ ↦ partialSpace errataW (errataS τ) τ) = fun τ ↦ -Real.exp (-τ) *
        Real.sin (errataS τ) + 2 * Real.exp (-4 * τ) * Real.cos (2 * errataS τ) -
        2 * Real.exp (-τ) * Real.cos (errataS τ) from funext fun τ ↦ errataWz_eq (errataS τ) τ]
    exact ((he1.neg.mul (Real.continuous_sin.comp hs_c)).add
      ((continuous_const.mul he4).mul
        (Real.continuous_cos.comp (continuous_const.mul hs_c)))).sub
      ((continuous_const.mul he1).mul (Real.continuous_cos.comp hs_c))
  refine ⟨(errataW_c4.continuous.comp (hs_c.prodMk continuous_id)
      : Continuous errataWm).continuousAt.continuousWithinAt, ?_⟩
  rw [show (fun τ ↦ coleHopfTransform 1 errataW (errataS τ) τ) = fun τ ↦ -2 * (partialSpace
    errataW (errataS τ) τ / errataW (errataS τ) τ) from funext fun τ ↦ by
      rw [coleHopfTransform_apply]; ring]
  exact (continuousAt_const.mul (hps_c.continuousAt.div
    (errataW_c4.continuous.comp (hs_c.prodMk continuous_id)).continuousAt (by
      dsimp
      linarith [errataW_pos_band (z := errataS 0) (t := 0) (by norm_num)]))).continuousWithinAt

private theorem errata_hx_c0 :
    ContinuousWithinAt (fun τ ↦ coleHopfTransform 1 errataW 0 τ) (Ici 0) 0 := by
  have he1 : Continuous fun τ : ℝ ↦ Real.exp (-τ) := Real.continuous_exp.comp continuous_neg
  have he4 : Continuous fun τ : ℝ ↦ Real.exp (-4 * τ) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [show (fun τ ↦ coleHopfTransform 1 errataW 0 τ) = _ from funext errata_hx_eq0]
  exact ((continuous_const.mul (he1.sub he4)).div (continuous_const.add he1) fun τ ↦ by
    dsimp; linarith [Real.exp_pos (-τ)]).continuousAt.continuousWithinAt

private theorem errata_hX0_dom {t : ℝ} (ht : 0 < t) :
    0 < 1 + 1 * coleHopfTransform 1 errataW 0 t := by
  have h0 : 0 ≤ coleHopfTransform 1 errataW 0 t := by
    rw [errata_hx_eq0]
    exact div_nonneg (by nlinarith [Real.exp_le_exp.mpr (by linarith : -4 * t ≤ -t)])
      (by linarith [Real.exp_pos (-t)])
  linarith

private theorem errata_hx_bd0 :
    ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (errataS τ) →
        ‖coleHopfTransform 1 errataW ξ τ‖ ≤ C) ∧
      ∀ τ, 0 < τ → τ < δ → ‖partialSpace (coleHopfTransform 1 errataW) 0 τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform 1 errataW) 0 τ‖ ≤ C ∧
        ‖partialSpace (coleHopfTransform 1 errataW) (errataS τ) τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform 1 errataW) (errataS τ) τ‖ ≤ C ∧
        ‖deriv errataS τ‖ ≤ C :=
  ⟨1, 100, one_pos, fun ξ τ hτ0 _ _ ↦ (errata_hbd_all ξ τ hτ0).1, fun τ hτ0 _ ↦
    ⟨(errata_hbd_all 0 τ hτ0).2.1, (errata_hbd_all 0 τ hτ0).2.2,
      (errata_hbd_all (errataS τ) τ hτ0).2.1, (errata_hbd_all (errataS τ) τ hτ0).2.2, by
        rw [(errataS_props τ).2.2.deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ0)]⟩⟩

private theorem errata_chain_from_hP1 {ε : ℝ} {h : ℝ → ℝ}
    (hP1 : IsProblemP1StarSolution ε h errataL errataV errataWm errataW errataS) :
    let x := coleHopfTransform 1 errataW; let Ψ := hodographPsiFromW 1 errataW errataS
    let θ := expSourceTransformTheta 1 Ψ
    IsProblemP2StarSolution ε 1 h errataL errataV errataWm x errataS ∧
    IsProblemP3StarSolution ε 1 h errataL errataV errataWm Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x errataS) ∧
    IsProblemP4StarSolution ε 1 1 h errataL errataV errataWm θ
      (parametricY0FromW 1 1 errataW) (parametricY1FromW 1 1 errataW errataS) ∧
    (∀ z t, 0 < t → 0 ≤ z → z ≤ errataS t →
      θ (parametricYFromW 1 1 errataW z t) t = parametricThetaFromW 1 1 errataW z t) ∧
    (∀ z t, parametricYFromW 1 1 errataW z t = expSourceCoordY 1 (x z t)) ∧
    (∀ t, parametricY0FromW 1 1 errataW t = expSourceBoundaryY 1 (reciprocalBoundaryX0 x) t) ∧
    (∀ t, parametricY1FromW 1 1 errataW errataS t =
      expSourceBoundaryY 1 (reciprocalBoundaryX1 x errataS) t) :=
  p1_to_p4_star_chain (ε := ε) (σ := 1) (m := 1) one_pos one_pos
    errata_hAdm_hP1.1 errata_hAdm_hP1.2.1 errata_hxs_c.1 hP1
    (errataS_props 0).2.2.differentiableAt.continuousAt.continuousWithinAt
    (fun _ hp ↦ lt_of_lt_of_le two_pos
      (errataW_pos_band (by linarith [(mem_closedMovingSlice_iff.mp hp).1])))
    (fun _ _ ↦ errataW_c4.contDiffAt.of_le (by norm_num))
    (fun _ _ ↦ diff_x_cd_rn (cd_xxx_rn (n := 1) errataW_c4.contDiffAt))
    (fun p hp ↦ have hM := mem_closedMovingSlice_iff.mp hp
      errata_hxz_pos hM.1.le hM.2.1 (hM.2.2.trans (errataS_props p.2).2.1.le))
    (fun _ ht ↦ errata_hX0_dom ht) (by rw [errata_hx_eq0 0]; simp)
    errata_hx_c0 errata_hxs_c.2 errata_hx_bd0

private theorem errata_hP4 :
    IsProblemP4StarSolution 1 1 1 (fun _ ↦ 1) errataL errataV errataWm
      (expSourceTransformTheta 1 (hodographPsiFromW 1 errataW errataS))
      (parametricY0FromW 1 1 errataW) (parametricY1FromW 1 1 errataW errataS) :=
  (errata_chain_from_hP1 errata_hAdm_hP1.2.2).2.2.1

/-- Counterexample disproof for the literal printed integrand `exp(m * Y₀(t)) - 1` in `(13d)^*`
(`main.tex:592`): exhibits a smooth admissible Robin witness (`ε = 1`, `σ = 1`, `m = 1`, `h = 1`)
solving `IsProblemP4StarSolution` yet violating `IsProblemP4StarPrintedSolution` (also serving as
non-vacuity for Theorem 2.12 in the Robin case `ε = 1`). -/
theorem theorem_2_12_convective_P4Star_printed_false :
    ∃ (ε σ m : ℝ) (h L v w_m : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ),
      (ε = 0 ∨ ε = 1) ∧ 0 < σ ∧ 0 < m ∧ (∀ t, 0 < h t) ∧ ContinuousOn h (Ioi 0) ∧
      IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧
        IsProblemP4StarSolution ε σ m h L v w_m θ Y₀ Y₁ ∧
      ¬ IsProblemP4StarPrintedSolution ε σ m h L v w_m θ Y₀ Y₁ := by
  obtain ⟨hAdm, hwm0, _⟩ := errata_hAdm_hP1
  refine ⟨1, 1, 1, fun _ ↦ 1, errataL, errataV, errataWm, _, _, _, Or.inr rfl, one_pos, one_pos,
    fun _ ↦ one_pos, continuousOn_const, hAdm, hwm0, errata_hP4, fun hpr ↦ ?_⟩
  rcases isProblemP4StarCore_iff.mp (isProblemP4StarSolution_iff.mp errata_hP4) with
    ⟨_, _, _, _, _, _, _, htrue, _⟩
  rcases isProblemP4StarCore_iff.mp (isProblemP4StarPrintedSolution_iff.mp hpr) with
    ⟨_, _, _, _, _, _, _, hbad, _⟩
  let x₀ : ℝ → ℝ := fun τ ↦ coleHopfTransform 1 errataW 0 τ
  have hx_eq0 (τ : ℝ) : x₀ τ = 4 * (Real.exp (-τ) - Real.exp (-4 * τ)) / (10 + Real.exp (-τ)) := by
    dsimp [x₀]; rw [coleHopfTransform_apply, errataWz_eq]; dsimp [errataW]; simp; ring
  have hx00_eq : x₀ 0 = 0 := by rw [hx_eq0 0]; simp
  let Y₀ := parametricY0FromW 1 1 errataW; have ht₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hexpY (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (1 / 10)) : Real.exp (1 * Y₀ τ) - 1 = x₀ τ := by
    dsimp [Y₀]; rw [parametricY0FromW_apply, parametricYFromW_apply, one_mul, one_div, inv_one,
      one_mul]
    have := Real.exp_le_exp.mpr (by linarith [hτ.1] : -4 * τ ≤ -τ)
    have : 0 ≤ x₀ τ := hx_eq0 τ ▸ div_nonneg (by nlinarith) (by linarith [Real.exp_pos (-τ)])
    rw [show 1 - 2 * 1 * partialSpace errataW 0 τ / (1 * errataW 0 τ) = 1 + x₀ τ from by
      dsimp [x₀]; rw [coleHopfTransform_apply]; ring, Real.exp_log (by linarith)]; ring
  let g : ℝ → ℝ := fun u ↦ 4 * (u - u ^ 4) / (10 + u)
  have hg_d (u : ℝ) (hu : u ∈ Icc (4 / 5 : ℝ) 1) :
      HasDerivAt g (4 * (10 - 3 * u ^ 4 - 40 * u ^ 3) / (10 + u) ^ 2) u := by
    have h10 : 10 + u ≠ 0 := by linarith [hu.1]
    exact ((((hasDerivAt_id' u).sub (hasDerivAt_pow 4 u)).const_mul 4).div
      ((hasDerivAt_const u 10).add (hasDerivAt_id' u)) (by dsimp; exact h10)).congr_deriv (by
        simp only [Nat.reduceSub, Nat.cast_ofNat, Pi.add_apply,
          Pi.sub_apply]; field_simp [h10]; ring)
  have hg_anti : StrictAntiOn g (Icc (4 / 5 : ℝ) 1) := strictAntiOn_of_deriv_neg
    (convex_Icc (4 / 5 : ℝ) 1)
      (fun u hu ↦ (hg_d u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hg_d u (Ioo_subset_Icc_self hu)).deriv]
      have h2 : (16 / 25 : ℝ) ≤ u ^ 2 := by nlinarith [hu.1]
      have h3 : (64 / 125 : ℝ) ≤ u ^ 3 := by nlinarith [hu.1, h2]
      exact div_neg_of_neg_of_pos (by linarith [show 0 ≤ u ^ 4 by positivity])
        (sq_pos_of_pos (by linarith [hu.1]))
  have hx0_inc : StrictMonoOn x₀ (Icc (0 : ℝ) (1 / 10)) := fun a ha b hb hab ↦ by
    have hu_mem (τ) (hτ : τ ∈ Icc (0 : ℝ) (1 / 10)) : Real.exp (-τ) ∈ Icc (4 / 5 : ℝ) 1 :=
      ⟨by linarith [Real.add_one_le_exp (-τ), hτ.2], Real.exp_le_one_iff.mpr (by linarith [hτ.1])⟩
    have hpow (τ : ℝ) : Real.exp (-4 * τ) = (Real.exp (-τ)) ^ 4 := by
      rw [show -4 * τ = (4 : ℕ) * (-τ) by ring, Real.exp_nat_mul]
    rw [hx_eq0 a, hx_eq0 b]; simp only [hpow]
    exact hg_anti (hu_mem b hb) (hu_mem a ha) (Real.exp_lt_exp.mpr (by linarith))
  have hpre_pos : 0 < ((1 : ℝ) * 1 +
    1 * (Real.exp (1 * Y₀ (1 / 10)) - 1) / (2 * 1)) * errataWm 0 := by
    have := hx0_inc.monotoneOn ⟨le_rfl, ht₀.le⟩ ⟨ht₀.le, le_rfl⟩ ht₀.le
    rw [hexpY (1 / 10) ⟨ht₀.le, le_rfl⟩, hx00_eq] at *; dsimp [errataWm, errataW, errataS]
    norm_num at *; linarith
  have hint_eq := Real.exp_injective (mul_left_cancel₀ hpre_pos.ne'
    (((htrue (1 / 10) ht₀).2.symm.trans (hbad (1 / 10) ht₀).2)))
  have hdiff_zero :
      ∫ τ in (0 : ℝ)..(1 / 10), ((1 : ℝ) ^ 2 * (x₀ (1 / 10)) ^ 2 / 4 -
        (1 : ℝ) ^ 2 * (x₀ τ) ^ 2 / 4) = 0 := by
    have hsub := intervalIntegral.integral_sub (htrue (1 / 10) ht₀).1 (hbad (1 / 10) ht₀).1
    have h_eq : (∫ τ in (0 : ℝ)..(1 / 10), ((1 ^ 2 * (Real.exp (1 * Y₀ τ) - 1) ^ 2 / (4 * 1 ^ 2) -
        1 * Real.exp (1 * Y₀ τ) / (2 * expSourceTransformTheta 1
          (hodographPsiFromW 1 errataW errataS) (Y₀ τ) τ)) -
        (1 ^ 2 * (Real.exp (1 * Y₀ (1 / 10)) - 1) ^ 2 / (4 * 1 ^ 2) -
        1 * Real.exp (1 * Y₀ τ) / (2 * expSourceTransformTheta 1
          (hodographPsiFromW 1 errataW errataS) (Y₀ τ) τ)))) =
        -∫ τ in (0 : ℝ)..(1 / 10), ((1 : ℝ) ^ 2 * (x₀ (1 / 10)) ^ 2 / 4 -
          (1 : ℝ) ^ 2 * (x₀ τ) ^ 2 / 4) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht₀.le] at hτ; rw [hexpY τ hτ, hexpY (1 / 10) ⟨ht₀.le, le_rfl⟩]; ring
    rw [hint_eq, sub_self] at hsub; linarith [hsub, h_eq]
  have hx0_cont : Continuous x₀ := by
    have he1 : Continuous fun τ : ℝ ↦ Real.exp (-τ) := Real.continuous_exp.comp continuous_neg
    have he4 : Continuous fun τ : ℝ ↦ Real.exp (-4 * τ) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [show x₀ = _ from funext hx_eq0]
    exact (continuous_const.mul (he1.sub he4)).div (continuous_const.add he1) fun τ ↦ by
      linarith [Real.exp_pos (-τ)]
  have hpos_int :
      0 < ∫ τ in (0 : ℝ)..(1 / 10), ((1 : ℝ) ^ 2 * (x₀ (1 / 10)) ^ 2 / 4 -
        (1 : ℝ) ^ 2 * (x₀ τ) ^ 2 / 4) :=
    intervalIntegral.integral_pos ht₀
      (continuousOn_const.sub (((hx0_cont.continuousOn.pow 2).const_mul ((1 : ℝ) ^ 2)).div_const 4))
      (fun τ hτ ↦ by
        have := le_trans (by rw [hx00_eq])
          (hx0_inc.monotoneOn ⟨le_rfl, ht₀.le⟩ (Ioc_subset_Icc_self hτ) hτ.1.le)
        have := hx0_inc.monotoneOn (Ioc_subset_Icc_self hτ) ⟨ht₀.le, le_rfl⟩ hτ.2; nlinarith)
      ⟨0, ⟨le_rfl, ht₀.le⟩, by
        have := hx0_inc ⟨le_rfl, ht₀.le⟩ ⟨ht₀.le, le_rfl⟩ ht₀; rw [hx00_eq] at this; nlinarith⟩
  linarith

private def neumannH (t : ℝ) : ℝ :=
  (2 * Real.exp (-t) - 2 * Real.exp (-4 * t)) / errataV t

private theorem errataV_pos {t : ℝ} (ht : 0 ≤ t) : 0 < errataV t := by
  have he1 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have he4 : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  dsimp [errataV]; linarith

private theorem neumannH_props :
    (∀ t, 0 < t → 0 < neumannH t) ∧ ContinuousOn neumannH (Ioi 0) := by
  have he1 : Continuous fun t : ℝ ↦ Real.exp (-t) := Real.continuous_exp.comp continuous_neg
  have he4 : Continuous fun t : ℝ ↦ Real.exp (-4 * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine ⟨fun t ht ↦ div_pos ?_ (errataV_pos ht.le), ?_⟩
  · have hlt : Real.exp (-4 * t) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  · rw [show neumannH = fun t ↦ (2 * Real.exp (-t) - 2 * Real.exp (-4 * t)) / errataV t from rfl,
      show errataV = fun t ↦ 10 + 3 * Real.exp (-t) - 2 * Real.exp (-4 * t) from rfl]
    exact (((continuous_const.mul he1).sub (continuous_const.mul he4)).continuousOn).div
      (((continuous_const.add (continuous_const.mul he1)).sub
        (continuous_const.mul he4)).continuousOn)
      fun t ht ↦ by
        have := errataV_pos (show (0 : ℝ) ≤ t from ht.le); dsimp [errataV] at this; exact this.ne'

private theorem neumann_hP1 :
    IsProblemP1StarSolution 0 neumannH errataL errataV errataWm errataW errataS := by
  obtain ⟨_, _, hP1⟩ := errata_hAdm_hP1
  rcases isProblemP1StarSolution_iff.mp hP1 with ⟨h1, h2, h3, h4, h5, h6, _, h8⟩
  refine isProblemP1StarSolution_iff.mpr ⟨h1, h2, h3, h4, h5, h6, fun t ht ↦
    ⟨(errataW_derivs 0 t).1.differentiableAt, ?_⟩, h8⟩
  have hv_ne : errataV t ≠ 0 := (errataV_pos ht.le).ne'
  rw [errataWz_eq]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero]
  dsimp [neumannH]
  rw [zero_mul, zero_sub, mul_neg, div_mul_cancel₀ _ hv_ne]
  ring

/-- Unconditional non-vacuity witness for `theorem_2_12_parametric_sol_robin_neumann` and
`(P_1^*)`–`(P_4^*)` in the Neumann case `ε = 0` (`σ = 1`, `m = 1`): exhibits an admissible
coefficient tuple `(h, L, v, w_m)` with `0 < h(t)` and `ContinuousOn h (Ioi 0)` on `(0, ∞)`
together with smooth solutions of `(P_1^*)`, `(P_2^*)`, `(P_3^*)`, and `(P_4^*)` satisfying
`(19)`–`(20)`. -/
theorem exists_neumann_P1Star_to_P4Star_solution :
    ∃ (h L v w_m : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
        (x Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ),
      (∀ t, 0 < t → 0 < h t) ∧ ContinuousOn h (Ioi 0) ∧
      IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧
      (∀ t, 0 < t → 0 < s t) ∧ (∀ t, 0 < t → X₀ t < X₁ t) ∧ (∀ t, 0 < t → Y₀ t < Y₁ t) ∧
      IsProblemP1StarSolution 0 h L v w_m w s ∧
      IsProblemP2StarSolution 0 1 h L v w_m x s ∧
      IsProblemP3StarSolution 0 1 h L v w_m Ψ X₀ X₁ ∧
      IsProblemP4StarSolution 0 1 1 h L v w_m θ Y₀ Y₁ ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
        θ (parametricYFromW 1 1 w z t) t = parametricThetaFromW 1 1 w z t) ∧
      (∀ z t, parametricYFromW 1 1 w z t = expSourceCoordY 1 (x z t)) ∧
      (∀ t, Y₀ t = expSourceBoundaryY 1 X₀ t) ∧
      (∀ t, Y₁ t = expSourceBoundaryY 1 X₁ t) := by
  obtain ⟨hAdm, hwm0, _⟩ := errata_hAdm_hP1
  obtain ⟨hh_pos, hh_cont⟩ := neumannH_props
  have hP1 := neumann_hP1
  obtain ⟨hp2, hp3, hp4, h19, hz, h0, h1⟩ := errata_chain_from_hP1 hP1
  exact ⟨neumannH, errataL, errataV, errataWm, errataW, errataS,
    coleHopfTransform 1 errataW, hodographPsiFromW 1 errataW errataS,
    reciprocalBoundaryX0 (coleHopfTransform 1 errataW),
    reciprocalBoundaryX1 (coleHopfTransform 1 errataW) errataS,
    expSourceTransformTheta 1 (hodographPsiFromW 1 errataW errataS),
    parametricY0FromW 1 1 errataW, parametricY1FromW 1 1 errataW errataS,
    hh_pos, hh_cont, hAdm, hwm0, (isProblemP1StarSolution_iff.mp hP1).1,
    (isProblemP3StarSolutionWithInit_iff.mp (isProblemP3StarSolution_iff.mp hp3)).1,
    (isProblemP4StarCore_iff.mp (isProblemP4StarSolution_iff.mp hp4)).1,
    hP1, hp2, hp3, hp4, h19, hz, h0, h1⟩

end Papers.arxiv_2501_08746

end
