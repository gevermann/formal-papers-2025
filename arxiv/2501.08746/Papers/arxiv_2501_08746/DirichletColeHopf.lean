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

public import Papers.arxiv_2501_08746.CalculusHelpers
public import Papers.arxiv_2501_08746.ParabolicSign
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2.1: Dirichlet Stefan Problem `(P_1)` and Cole-Hopf Equivalence with `(P_2)`

This module formalizes the Cole-Hopf equivalence between the Dirichlet Stefan problem `(P_1)` and
the Burgers moving boundary problem `(P_2)` in Section 2.1 (`main.tex:154-284`) of
`arXiv:2501.08746` under standard Lean axioms, building on `ParabolicSign` and `CalculusHelpers`.

## Main results

* `coleHopfTransform_partialTime`, `coleHopfTransform_partialSpace`,
  `coleHopfTransform_partialSpace2`, `coleHopfTransform_burgers_eq`,
  `coleHopfTransform_boundary_s`, `coleHopfTransform_partialSpace_boundary_s`,
  `coleHopfTransform_integral_eq`: identities (5) (`\label{xzproblema1}`, `main.tex:181-226`).
* `theorem_2_2_theo_1_2`: Theorem 2.2 (`\label{theo_1-2}`, `main.tex:157-227`), mapping `(P_1)` to
  `(P_2)`.
* `inverseColeHopfTransform_partialSpace`, `inverseColeHopfTransform_partialSpace2`,
  `inverseColeHopfTransform_partialTime`, `burgers_integral_identity_aux22`: identities (5)–(6)
  (`\label{aux21}`, `\label{aux22}`, `main.tex:244-257`).
* `theorem_2_3_inverse_coleHopf`: Theorem 2.3 (`main.tex:231-270`), mapping `(P_2)` to `(P_1)`.
* `coleHopfTransform_inverseColeHopfTransform`, `inverseColeHopfTransform_coleHopfTransform`:
  pointwise mutual inversion.
* `remark_2_4_signo_x`, `remark_2_4_signo_x_on_domain`: Remark 2.4 (`\label{signo x}`).
* `remark_2_5_differential_dx`, `remark_2_5_reciprocal_dz`: Remark 2.5 (`\label{RT}`).
* `isProblemP1Solution_exp_model`, `exists_problemP1_and_problemP2_solution`,
  `exists_problemP2_to_problemP1_solution`, `isProblemP1Solution_heatKernel_model`,
  `exists_problemP1_and_problemP2_heatKernel`, `exists_problemP2_to_problemP1_heatKernel`:
  non-vacuity witnesses.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2501_08746

/-! ### 1. Cole-Hopf Derivative Identities and Theorem 2.2 (`main.tex:157-227`) -/

/-- First identity of (5) (`\label{xzproblema1}`, `main.tex:183`): time derivative of the
Cole-Hopf transform `x(z, t) = -(2 / σ) * (w_z(z, t) / w(z, t))`:
`x_t = -(2 / σ) * (w_{zt} / w - w_z * w_t / w^2)`. -/
theorem coleHopfTransform_partialTime (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ)
    (hw : w z t ≠ 0)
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
  rw [partialTime_apply, h3.deriv]
  field_simp [hw]

/-- Second identity of (5) (`\label{xzproblema1}`, `main.tex:184`): first spatial derivative of the
Cole-Hopf transform `x(z, t) = -(2 / σ) * (w_z(z, t) / w(z, t))`:
`x_z = -(2 / σ) * (w_{zz} / w - w_z^2 / w^2)`. -/
theorem coleHopfTransform_partialSpace (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ)
    (hw : w z t ≠ 0)
    (hd_w : DifferentiableAt ℝ (fun ξ ↦ w ξ t) z)
    (hd_wz : DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ t) z) :
    partialSpace (coleHopfTransform σ w) z t =
      -(2 / σ) * (partialSpace2 w z t / w z t -
        (partialSpace w z t) ^ 2 / (w z t) ^ 2) := by
  have h3 : HasDerivAt (fun ξ ↦ coleHopfTransform σ w ξ t)
      (-(2 / σ) * ((partialSpace2 w z t * w z t -
        partialSpace w z t * partialSpace w z t) / (w z t) ^ 2)) z := by
    simp only [coleHopfTransform_apply]
    exact ((hasDerivAt_partialSpace2 hd_wz).div (hasDerivAt_partialSpace hd_w) hw).const_mul
      (-(2 / σ))
  rw [partialSpace_apply, h3.deriv]
  field_simp [hw]

/-- Third identity of (5) (`\label{xzproblema1}`, `main.tex:185`): second spatial derivative of the
Cole-Hopf transform `x(z, t) = -(2 / σ) * (w_z(z, t) / w(z, t))`:
`x_{zz} = -(2 / σ) * (w_{zzz} / w - 3 * w_z * w_{zz} / w^2 + 2 * w_z^3 / w^3)`. -/
theorem coleHopfTransform_partialSpace2 (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ)
    (hw_nhds : ∀ᶠ ξ in 𝓝 z, w ξ t ≠ 0 ∧
      DifferentiableAt ℝ (fun η ↦ w η t) ξ ∧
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
    exact (coleHopfTransform_partialSpace σ w ξ t hξw hξdw hξdwz).symm
  rw [partialSpace2_apply,
    (((hq1.sub hq2).const_mul (-(2 / σ))).congr_of_eventuallyEq hev.symm).deriv]
  dsimp only [d]; field_simp [hw]; ring

/-- Burgers' equation (3a) (`\label{P2-1}`, `main.tex:191-196`) for the Cole-Hopf transform
`x = coleHopfTransform σ w` of a solution `w` to the heat equation `w_{zz} = w_t`. -/
theorem coleHopfTransform_burgers_eq (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ)
    (hσ : σ ≠ 0)
    (hw_nhds : ∀ᶠ ξ in 𝓝 z, w ξ t ≠ 0 ∧
      DifferentiableAt ℝ (fun η ↦ w η t) ξ ∧
      DifferentiableAt ℝ (fun η ↦ partialSpace w η t) ξ)
    (hd_wzz : DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ t) z)
    (hd_wt : DifferentiableAt ℝ (fun τ ↦ w z τ) t)
    (hd_wzt : DifferentiableAt ℝ (fun τ ↦ partialSpace w z τ) t)
    (h_heat : partialSpace2 w z t = partialTime w z t)
    (h_heat_z : partialSpace3 w z t = partialTime (partialSpace w) z t) :
    partialTime (coleHopfTransform σ w) z t =
      partialSpace2 (coleHopfTransform σ w) z t -
        σ * coleHopfTransform σ w z t *
          partialSpace (coleHopfTransform σ w) z t := by
  rcases hw_nhds.self_of_nhds with ⟨hw, hd_w, hd_wz⟩
  rw [coleHopfTransform_partialTime σ w z t hw hd_wt hd_wzt,
    coleHopfTransform_partialSpace2 σ w z t hw_nhds hd_wzz,
    coleHopfTransform_partialSpace σ w z t hw hd_w hd_wz,
    coleHopfTransform_apply, ← h_heat, ← h_heat_z]
  field_simp [hσ, hw]; ring

/-- Moving boundary condition (3b) (`\label{P2-2}`, `main.tex:198-203`): from (1b)
`w_z(s(t), t) = -L(t) * s'(t)` and (1c) `w(s(t), t) = w_m(t)` with `σ ≠ 0` and `w_m(t) ≠ 0`,
the Cole-Hopf transform satisfies `x(s(t), t) = (2 / σ) * (L(t) / w_m(t)) * s'(t)`. -/
theorem coleHopfTransform_boundary_s (σ : ℝ) (L w_m : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ)
    (hσ : σ ≠ 0) (hwm : w_m t ≠ 0)
    (h1b : partialSpace w (s t) t = -L t * deriv s t)
    (h1c : w (s t) t = w_m t) :
    coleHopfTransform σ w (s t) t = (2 / σ) * (L t / w_m t) * deriv s t := by
  rw [coleHopfTransform_apply, h1b, h1c]
  field_simp [hσ, hwm]

/-- Moving boundary derivative condition (3c) (`\label{P2-3}`, `main.tex:205-216`): from the chain
rule along `(s(t), t)`, `w_z(s(t), t) * s'(t) + w_t(s(t), t) = w_m'(t)`, the heat relation
`w_{zz}(s(t), t) = w_t(s(t), t)`, and the boundary conditions (1b)–(1c), the Cole-Hopf transform
satisfies
`x_z(s(t), t) = -(2 / σ) * (w_m'(t) / w_m(t)) + (σ / 2) * x(s(t), t)^2 * (1 - w_m(t) / L(t))`. -/
theorem coleHopfTransform_partialSpace_boundary_s (σ : ℝ) (L w_m : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ)
    (hσ : σ ≠ 0) (hwm : w_m t ≠ 0) (hL : L t ≠ 0)
    (hd_w : DifferentiableAt ℝ (fun ξ ↦ w ξ t) (s t))
    (hd_wz : DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ t) (s t))
    (h1b : partialSpace w (s t) t = -L t * deriv s t)
    (h1c : w (s t) t = w_m t)
    (h_heat_s : partialSpace2 w (s t) t = partialTime w (s t) t)
    (h_chain : partialSpace w (s t) t * deriv s t + partialTime w (s t) t = deriv w_m t) :
    partialSpace (coleHopfTransform σ w) (s t) t =
      -(2 / σ) * (deriv w_m t / w_m t) +
        (σ / 2) * (coleHopfTransform σ w (s t) t) ^ 2 * (1 - w_m t / L t) := by
  have h_wt : partialTime w (s t) t = deriv w_m t - partialSpace w (s t) t * deriv s t := by
    linarith
  rw [coleHopfTransform_partialSpace σ w (s t) t (h1c.symm ▸ hwm) hd_w hd_wz,
    coleHopfTransform_boundary_s σ L w_m w s t hσ hwm h1b h1c, h_heat_s, h_wt, h1b, h1c]
  field_simp [hσ, hwm, hL]; ring

/-- Integral condition (3d) (`\label{P2-4}`, `main.tex:220-226`): integrating
`x(ξ, t) = -(2 / σ) * (w_z(ξ, t) / w(ξ, t))` over `[0, s(t)]` and using (1c) `w(s(t), t) = w_m(t)`
and (1d) `w(0, t) = v(t)` yields `∫ ξ in 0..s(t), x(ξ, t) = (2 / σ) * ln(v(t) / w_m(t))`. -/
theorem coleHopfTransform_integral_eq (σ : ℝ) (v w_m : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ)
    (hv : v t ≠ 0) (hwm : w_m t ≠ 0)
    (hw_ne : ∀ ξ ∈ uIcc 0 (s t), w ξ t ≠ 0)
    (hd_w : ∀ ξ ∈ uIcc 0 (s t), DifferentiableAt ℝ (fun η ↦ w η t) ξ)
    (hint : IntervalIntegrable (fun ξ ↦ coleHopfTransform σ w ξ t) volume 0 (s t))
    (h1c : w (s t) t = w_m t) (h1d : w 0 t = v t) :
    (∫ ξ in (0 : ℝ)..(s t), coleHopfTransform σ w ξ t) =
      (2 / σ) * Real.log (v t / w_m t) := by
  have h_deriv : ∀ ξ ∈ uIcc 0 (s t),
      HasDerivAt (fun η ↦ -(2 / σ) * Real.log (w η t))
        (coleHopfTransform σ w ξ t) ξ := fun ξ hξ ↦ by
    rw [coleHopfTransform_apply]
    exact ((hasDerivAt_partialSpace (hd_w ξ hξ)).log (hw_ne ξ hξ)).const_mul (-(2 / σ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hint,
    h1c, h1d, Real.log_div hv hwm]; ring

/-- Open-interval version of (3d) (`\label{P2-4}`, `main.tex:220-226`) for `s(t) > 0`, requiring
only continuity and non-vanishing on `[0, s(t)]` and differentiability on `(0, s(t))`. -/
theorem coleHopfTransform_integral_eq_Ioo (σ : ℝ) (v w_m : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ)
    (hs_pos : 0 < s t) (hv : v t ≠ 0) (hwm : w_m t ≠ 0)
    (hw_cont : ContinuousOn (fun η ↦ w η t) (Icc 0 (s t)))
    (hw_ne : ∀ ξ ∈ Icc 0 (s t), w ξ t ≠ 0)
    (hd_w : ∀ ξ ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun η ↦ w η t) ξ)
    (hint : IntervalIntegrable (fun ξ ↦ coleHopfTransform σ w ξ t) volume 0 (s t))
    (h1c : w (s t) t = w_m t) (h1d : w 0 t = v t) :
    (∫ ξ in (0 : ℝ)..(s t), coleHopfTransform σ w ξ t) =
      (2 / σ) * Real.log (v t / w_m t) := by
  have h_cont : ContinuousOn (fun η ↦ -(2 / σ) * Real.log (w η t)) (Icc 0 (s t)) :=
    continuousOn_const.mul (hw_cont.log hw_ne)
  have h_deriv : ∀ ξ ∈ Ioo 0 (s t),
      HasDerivAt (fun η ↦ -(2 / σ) * Real.log (w η t))
        (coleHopfTransform σ w ξ t) ξ := fun ξ hξ ↦ by
    rw [coleHopfTransform_apply]
    exact ((hasDerivAt_partialSpace (hd_w ξ hξ)).log
      (hw_ne ξ (Ioo_subset_Icc_self hξ))).const_mul (-(2 / σ))
  rw [integral_eq_sub_of_hasDerivAt_Ioo hs_pos h_cont h_deriv hint,
    h1c, h1d, Real.log_div hv hwm]; ring

private theorem isOpen_movingDomain {s : ℝ → ℝ}
    (hs_diff : ∀ t, 0 < t → DifferentiableAt ℝ s t) :
    IsOpen (movingDomain s) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨z, t⟩ hp
  rw [mem_movingDomain_iff] at hp
  have h_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (z, t), 0 < q.2 ∧ 0 < q.1 ∧ 0 < s q.2 - q.1 :=
    (continuousAt_snd.eventually (lt_mem_nhds hp.1)).and
      ((continuousAt_fst.eventually (lt_mem_nhds hp.2.1)).and
        ((((hs_diff t hp.1).continuousAt.comp continuousAt_snd).sub continuousAt_fst).eventually
          (lt_mem_nhds (sub_pos.mpr hp.2.2))))
  exact h_ev.mono fun _ hq ↦ mem_movingDomain_iff.mpr ⟨hq.1, hq.2.1, sub_pos.mp hq.2.2⟩

private theorem hasDerivAt_partialSpace_time_of_contDiffAt2 {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hw : ContDiffAt ℝ 2 (Function.uncurry w) (z, t)) :
    HasDerivAt (fun τ ↦ partialSpace w z τ)
      (fderiv ℝ (fderiv ℝ (Function.uncurry w)) (z, t) (0, 1) (1, 0)) t := by
  have hw1 : ContDiffAt ℝ 1 (Function.uncurry w) (z, t) := hw.of_le (by simp)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry w)) (z, t) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev_diff : ∀ᶠ p : ℝ × ℝ in 𝓝 (z, t), DifferentiableAt ℝ (Function.uncurry w) p :=
    (hw1.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have h_ps_eq :
      (fun τ ↦ partialSpace w z τ) =ᶠ[𝓝 t]
        fun τ ↦ fderiv ℝ (Function.uncurry w) (z, τ) (1, 0) :=
    ((continuousAt_const.prodMk continuous_id.continuousAt).tendsto.eventually
      hev_diff).mono fun τ hτ ↦ by
      dsimp only [id_eq] at hτ
      have hcomp := hτ.hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_id' z).prodMk (hasDerivAt_const z τ))
      dsimp only; rw [partialSpace_apply]; exact hcomp.deriv
  have h_eval_space :
      HasFDerivAt (fun p ↦ fderiv ℝ (Function.uncurry w) p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry w)) (z, t))) (z, t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (z, t) hfderiv_diff.hasFDerivAt
  exact (h_eval_space.comp_hasDerivAt t
    ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))).congr_of_eventuallyEq h_ps_eq

private theorem continuousOn_partialTime_partialSpace_of_contDiffAt2
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hw_c2 : ∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry w) p) :
    ContinuousOn (Function.uncurry (partialTime (partialSpace w))) (movingDomain s) := fun p hp ↦ by
  have h1 : ContinuousAt (fderiv ℝ (fderiv ℝ (Function.uncurry w))) p :=
    ((hw_c2 p hp).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by simp)
  have h2 : ContinuousAt
      (fun q ↦ fderiv ℝ (fderiv ℝ (Function.uncurry w)) q (0, 1) (1, 0)) p :=
    (h1.clm_apply continuousAt_const).clm_apply continuousAt_const
  refine h2.continuousWithinAt.congr (fun q hq ↦ ?_) ?_
  · rw [Function.uncurry_apply_pair, partialTime_apply,
      (hasDerivAt_partialSpace_time_of_contDiffAt2 (hw_c2 q hq)).deriv]
  · rw [Function.uncurry_apply_pair, partialTime_apply,
      (hasDerivAt_partialSpace_time_of_contDiffAt2 (hw_c2 p hp)).deriv]

private theorem heat_eq_at_boundary_of_continuousWithinAt {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t : ℝ}
    (hs_pos : 0 < s t)
    (h_heat : ∀ z τ, 0 < τ → 0 < z → z < s τ → partialSpace2 w z τ = partialTime w z τ)
    (ht : 0 < t)
    (hwzz_cont_s : ContinuousWithinAt (Function.uncurry (partialSpace2 w)) (movingDomain s)
      (s t, t))
    (hwt_cont_s : ContinuousWithinAt (Function.uncurry (partialTime w)) (movingDomain s)
      (s t, t)) :
    partialSpace2 w (s t) t = partialTime w (s t) t := by
  have hγ_tend : Tendsto (fun ξ : ℝ ↦ (ξ, t)) (𝓝[<] (s t)) (𝓝[movingDomain s] (s t, t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs_pos] with ξ hξ
    exact mem_movingDomain_iff.mpr ⟨ht, hξ.1, hξ.2⟩
  have hev : (fun ξ ↦ partialSpace2 w ξ t) =ᶠ[𝓝[<] (s t)] fun ξ ↦ partialTime w ξ t := by
    filter_upwards [Ioo_mem_nhdsLT hs_pos] with ξ hξ; exact h_heat ξ t ht hξ.1 hξ.2
  exact tendsto_nhds_unique_of_eventuallyEq (hwzz_cont_s.tendsto.comp hγ_tend)
    (hwt_cont_s.tendsto.comp hγ_tend) hev

/-- Theorem 2.2 (`\label{theo_1-2}`, `main.tex:157-227`): if `(w, s)` is a solution to the
Dirichlet Stefan problem `(P_1)` satisfying classical regularity in `D` and along the boundary
(without requiring `w_m(0) > 0` or any intermediate proof-step hypotheses), then
`(coleHopfTransform σ w, s)` is a solution to the Burgers moving boundary problem `(P_2)`. -/
theorem theorem_2_2_theo_1_2 {σ : ℝ} {L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hσ : 0 < σ)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont0 : ContinuousWithinAt s (Ici 0) 0)
    (hw_cont_bt : ∀ T > 0, ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hw_c2 : ∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry w) p)
    (hd_wzz : ∀ p ∈ movingDomain s,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1)
    (hwzzz_cont : ContinuousOn (Function.uncurry (partialSpace3 w)) (movingDomain s))
    (hwz_cont_slice : ContinuousOn (Function.uncurry (partialSpace w)) (closedMovingSlice s))
    (hw_diff_s : ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry w) (s t, t))
    (hd_wzs : ∀ t, 0 < t → DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ t) (s t))
    (hwzz_cont_s : ∀ t, 0 < t →
      ContinuousWithinAt (Function.uncurry (partialSpace2 w)) (movingDomain s) (s t, t))
    (hwt_cont_s : ∀ t, 0 < t →
      ContinuousWithinAt (Function.uncurry (partialTime w)) (movingDomain s) (s t, t)) :
    IsProblemP2Solution σ L v w_m (coleHopfTransform σ w) s := by
  rcases isProblemP1Solution_iff.mp hP1 with
    ⟨hs_pos, hs_diff, hw_reg, h_heat, h_stefan, hws, hw0, hs_zero⟩
  rcases isClassicalHeatRegOn_iff.mp hw_reg with
    ⟨hw_cont_D, hwz_cont_D, hwt_cont_D, hwzz_cont_D, hw_diff⟩
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have h_open : IsOpen (movingDomain s) := isOpen_movingDomain hs_diff
  have hw_pos_slice : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → 0 < w z t := fun z t ht hz0 hzs ↦ by
    have hs_cont := IsProblemP1Solution.continuousOn_s_Ico hP1 hs_cont0 (t + 1)
    have hmem : (z, t) ∈ boundedMovingDomain s (t + 1) ∪ parabolicBoundary s (t + 1) := by
      by_cases hz_0 : z = 0
      · exact Or.inr (mem_parabolicBoundary_iff.mpr ⟨ht.le, by linarith, Or.inl hz_0⟩)
      · by_cases hz_s : z = s t
        · exact Or.inr (mem_parabolicBoundary_iff.mpr ⟨ht.le, by linarith, Or.inr hz_s⟩)
        · exact Or.inl (mem_boundedMovingDomain_iff.mpr
            ⟨ht, by linarith, lt_of_le_of_ne hz0 (Ne.symm hz_0), lt_of_le_of_ne hzs hz_s⟩)
    exact lemma_2_1_signos_pos_of_nonneg hAdm hP1 hs_cont (hw_cont_bt (t + 1) (by linarith)) hmem ht
  have hw_nhds : ∀ z t, 0 < t → 0 < z → z < s t →
      ∀ᶠ ξ in 𝓝 z, w ξ t ≠ 0 ∧ DifferentiableAt ℝ (fun η ↦ w η t) ξ ∧
        DifferentiableAt ℝ (fun η ↦ partialSpace w η t) ξ := fun z t ht hz0 hzs ↦ by
    have h_ev : ∀ᶠ ξ in 𝓝 z, (ξ, t) ∈ movingDomain s :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
        (h_open.mem_nhds (mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩))
    filter_upwards [h_ev] with ξ hξ
    have hξM := mem_movingDomain_iff.mp hξ
    exact ⟨(hw_pos_slice ξ t hξM.1 hξM.2.1.le hξM.2.2.le).ne',
      (hw_diff (ξ, t) hξ).1, (hw_diff (ξ, t) hξ).2.2⟩
  have h_heat_z : ∀ z t, 0 < t → 0 < z → z < s t →
      partialSpace3 w z t = partialTime (partialSpace w) z t := fun z t ht hz0 hzs ↦ by
    have h_ev : ∀ᶠ ξ in 𝓝 z, (ξ, t) ∈ movingDomain s :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
        (h_open.mem_nhds (mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩))
    have h_eq : (fun ξ ↦ partialSpace2 w ξ t) =ᶠ[𝓝 z] fun ξ ↦ partialTime w ξ t :=
      h_ev.mono fun ξ hξ ↦
        have hξM := mem_movingDomain_iff.mp hξ; h_heat ξ t hξM.1 hξM.2.1 hξM.2.2
    rw [partialSpace3_apply,
      show deriv (deriv (fun ξ ↦ w ξ t)) = fun ξ ↦ partialSpace2 w ξ t from
        funext fun ξ ↦ (partialSpace2_apply w ξ t).symm,
      h_eq.deriv_eq, ← partialSpace_apply]
    exact partialSpace_partialTime_eq (hw_c2 (z, t) (mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩))
  have hd_wzt : ∀ p ∈ movingDomain s,
      DifferentiableAt ℝ (fun τ ↦ partialSpace w p.1 τ) p.2 := fun p hp ↦
    (hasDerivAt_partialSpace_time_of_contDiffAt2 (hw_c2 p hp)).differentiableAt
  have hwzt_cont := continuousOn_partialTime_partialSpace_of_contDiffAt2 hw_c2
  have h_burgers : ∀ z t, 0 < t → 0 < z → z < s t →
      partialTime (coleHopfTransform σ w) z t =
        partialSpace2 (coleHopfTransform σ w) z t -
          σ * coleHopfTransform σ w z t * partialSpace (coleHopfTransform σ w) z t :=
    fun z t ht hz0 hzs ↦
      have hp : (z, t) ∈ movingDomain s := mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩
      coleHopfTransform_burgers_eq σ w z t hσ_ne (hw_nhds z t ht hz0 hzs) (hd_wzz (z, t) hp)
        (hw_diff (z, t) hp).2.1 (hd_wzt (z, t) hp) (h_heat z t ht hz0 hzs) (h_heat_z z t ht hz0 hzs)
  have hx_reg : IsClassicalHeatRegOn (coleHopfTransform σ w) (movingDomain s) := by
    have hw_ne_D : ∀ p ∈ movingDomain s, w p.1 p.2 ≠ 0 := fun p hp ↦
      have hpM := mem_movingDomain_iff.mp hp
      (hw_pos_slice p.1 p.2 hpM.1 hpM.2.1.le hpM.2.2.le).ne'
    have hx_cont : ContinuousOn (Function.uncurry (coleHopfTransform σ w)) (movingDomain s) := by
      rw [show Function.uncurry (coleHopfTransform σ w) =
          fun p : ℝ × ℝ ↦ -(2 / σ) * (Function.uncurry (partialSpace w) p / Function.uncurry w p)
          from funext fun ⟨z, t⟩ ↦ coleHopfTransform_apply σ w z t]
      exact (continuousOn_const (c := -(2 / σ))).mul (hwz_cont_D.div hw_cont_D hw_ne_D)
    have hxz_cont : ContinuousOn (Function.uncurry (partialSpace (coleHopfTransform σ w)))
        (movingDomain s) :=
      ((continuousOn_const (c := -(2 / σ))).mul ((hwzz_cont_D.div hw_cont_D hw_ne_D).sub
        ((hwz_cont_D.pow 2).div (hw_cont_D.pow 2) fun p hp ↦ pow_ne_zero 2 (hw_ne_D p hp)))).congr
        fun p hp ↦ by
          rw [Function.uncurry_apply_pair]
          dsimp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply]
          exact coleHopfTransform_partialSpace σ w p.1 p.2 (hw_ne_D p hp)
            (hw_diff p hp).1 (hw_diff p hp).2.2
    have hxt_cont : ContinuousOn (Function.uncurry (partialTime (coleHopfTransform σ w)))
        (movingDomain s) :=
      ((continuousOn_const (c := -(2 / σ))).mul ((hwzt_cont.div hw_cont_D hw_ne_D).sub
        ((hwz_cont_D.mul hwt_cont_D).div (hw_cont_D.pow 2)
          fun p hp ↦ pow_ne_zero 2 (hw_ne_D p hp)))).congr fun p hp ↦ by
        rw [Function.uncurry_apply_pair]
        dsimp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply]
        exact coleHopfTransform_partialTime σ w p.1 p.2 (hw_ne_D p hp)
          (hw_diff p hp).2.1 (hd_wzt p hp)
    have hxzz_cont : ContinuousOn (Function.uncurry (partialSpace2 (coleHopfTransform σ w)))
        (movingDomain s) :=
      ((continuousOn_const (c := -(2 / σ))).mul
        (((hwzzz_cont.div hw_cont_D hw_ne_D).sub
          (((continuousOn_const (c := (3 : ℝ)).mul hwz_cont_D).mul hwzz_cont_D).div
            (hw_cont_D.pow 2) fun p hp ↦ pow_ne_zero 2 (hw_ne_D p hp))).add
          ((continuousOn_const (c := (2 : ℝ)).mul (hwz_cont_D.pow 3)).div
            (hw_cont_D.pow 3) fun p hp ↦ pow_ne_zero 3 (hw_ne_D p hp)))).congr fun p hp ↦ by
        have hpM := mem_movingDomain_iff.mp hp
        rw [Function.uncurry_apply_pair]
        dsimp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
        exact coleHopfTransform_partialSpace2 σ w p.1 p.2
          (hw_nhds p.1 p.2 hpM.1 hpM.2.1 hpM.2.2) (hd_wzz p hp)
    refine isClassicalHeatRegOn_iff.mpr ⟨hx_cont, hxz_cont, hxt_cont, hxzz_cont, fun p hp ↦ ?_⟩
    have hpM := mem_movingDomain_iff.mp hp
    have hne := hw_ne_D p hp
    refine ⟨?_, ?_, ?_⟩
    · rw [show (fun ξ ↦ coleHopfTransform σ w ξ p.2) =
          fun ξ ↦ -(2 / σ) * (partialSpace w ξ p.2 / w ξ p.2) from
        funext fun ξ ↦ coleHopfTransform_apply σ w ξ p.2]
      exact ((hw_diff p hp).2.2.div (hw_diff p hp).1 hne).const_mul _
    · rw [show (fun τ ↦ coleHopfTransform σ w p.1 τ) =
          fun τ ↦ -(2 / σ) * (partialSpace w p.1 τ / w p.1 τ) from
        funext fun τ ↦ coleHopfTransform_apply σ w p.1 τ]
      exact ((hd_wzt p hp).div (hw_diff p hp).2.1 hne).const_mul _
    · have hev_eq : (fun ξ ↦ partialSpace (coleHopfTransform σ w) ξ p.2) =ᶠ[𝓝 p.1]
          fun ξ ↦ -(2 / σ) * (partialSpace2 w ξ p.2 / w ξ p.2 -
            (partialSpace w ξ p.2) ^ 2 / (w ξ p.2) ^ 2) := by
        filter_upwards [hw_nhds p.1 p.2 hpM.1 hpM.2.1 hpM.2.2] with ξ ⟨hξw, hξdw, hξdwz⟩
        exact coleHopfTransform_partialSpace σ w ξ p.2 hξw hξdw hξdwz
      exact ((((hd_wzz p hp).div (hw_diff p hp).1 hne).sub
        (((hw_diff p hp).2.2.pow 2).div ((hw_diff p hp).1.pow 2)
          (pow_ne_zero 2 hne))).const_mul _).congr_of_eventuallyEq hev_eq
  rw [isProblemP2Solution_iff]
  refine ⟨hs_pos, hs_diff, hx_reg, h_burgers,
    fun t ht ↦ coleHopfTransform_boundary_s σ L w_m w s t hσ_ne (hAdm.wm_ne_zero ht)
      (h_stefan t ht).2 (hws t ht),
    fun t ht ↦ ?_, fun t ht ↦ ?_, hs_zero⟩
  · have hwm_ne := hAdm.wm_ne_zero ht
    have h_diff_x_s : DifferentiableAt ℝ (fun ξ ↦ coleHopfTransform σ w ξ t) (s t) := by
      rw [show (fun ξ ↦ coleHopfTransform σ w ξ t) =
          fun ξ ↦ -(2 / σ) * (partialSpace w ξ t / w ξ t) from
        funext fun ξ ↦ coleHopfTransform_apply σ w ξ t]
      exact ((hd_wzs t ht).div (h_stefan t ht).1 ((hws t ht).symm ▸ hwm_ne)).const_mul _
    have h_chain_s : partialSpace w (s t) t * deriv s t + partialTime w (s t) t = deriv w_m t := by
      have hev : (fun τ ↦ w (s τ) τ) =ᶠ[𝓝 t] w_m :=
        eventually_nhds_iff.mpr ⟨Ioi 0, fun τ hτ ↦ hws τ hτ, isOpen_Ioi, ht⟩
      exact ((hasDerivAt_comp_curve (hw_diff_s t ht) (hs_diff t ht)).congr_of_eventuallyEq
        hev.symm).unique (hAdm.differentiableAt_wm ht).hasDerivAt
    exact ⟨h_diff_x_s, coleHopfTransform_partialSpace_boundary_s σ L w_m w s t hσ_ne hwm_ne
      (hAdm.L_ne_zero ht) (h_stefan t ht).1 (hd_wzs t ht) (h_stefan t ht).2 (hws t ht)
      (heat_eq_at_boundary_of_continuousWithinAt (hs_pos t ht) h_heat ht
        (hwzz_cont_s t ht) (hwt_cont_s t ht)) h_chain_s⟩
  · have hw_cont_Icc : ContinuousOn (fun η ↦ w η t) (Icc 0 (s t)) :=
      (hw_cont_bt (t + 1) (by linarith)).comp (continuousOn_id.prodMk continuousOn_const)
        fun ξ hξ ↦ by
          by_cases hξ0 : ξ = 0
          · exact Or.inr (mem_parabolicBoundary_iff.mpr ⟨ht.le, by linarith, Or.inl hξ0⟩)
          · by_cases hξs : ξ = s t
            · exact Or.inr (mem_parabolicBoundary_iff.mpr ⟨ht.le, by linarith, Or.inr hξs⟩)
            · exact Or.inl (mem_boundedMovingDomain_iff.mpr
                ⟨ht, by linarith, lt_of_le_of_ne hξ.1 (Ne.symm hξ0), lt_of_le_of_ne hξ.2 hξs⟩)
    have hw_ne_Icc : ∀ ξ ∈ Icc 0 (s t), w ξ t ≠ 0 := fun ξ hξ ↦ (hw_pos_slice ξ t ht hξ.1 hξ.2).ne'
    have hwz_cont_Icc : ContinuousOn (fun η ↦ partialSpace w η t) (Icc 0 (s t)) :=
      hwz_cont_slice.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hξ ↦ mem_closedMovingSlice_iff.mpr ⟨ht, hξ.1, hξ.2⟩
    have hint_x : IntervalIntegrable (fun ξ ↦ coleHopfTransform σ w ξ t) volume 0 (s t) := by
      have h_cont_x : ContinuousOn (fun η ↦ coleHopfTransform σ w η t) (Icc 0 (s t)) := by
        rw [show (fun η ↦ coleHopfTransform σ w η t) =
            fun η ↦ -(2 / σ) * (partialSpace w η t / w η t) from
          funext fun η ↦ coleHopfTransform_apply σ w η t]
        exact (continuousOn_const (c := -(2 / σ))).mul (hwz_cont_Icc.div hw_cont_Icc hw_ne_Icc)
      exact (h_cont_x.mono (uIcc_of_le (hs_pos t ht).le ▸ subset_rfl)).intervalIntegrable
    exact ⟨hint_x, coleHopfTransform_integral_eq_Ioo σ v w_m w s t (hs_pos t ht)
      (hAdm.v_ne_zero ht) (hAdm.wm_ne_zero ht) hw_cont_Icc hw_ne_Icc
      (fun ξ hξ ↦ (hw_diff (ξ, t) (mem_movingDomain_iff.mpr ⟨ht, hξ.1, hξ.2⟩)).1)
      hint_x (hws t ht) (hw0 t ht)⟩

/-! ### 2. Inverse Cole-Hopf Transformation and Theorem 2.3 (`main.tex:231-270`) -/

/-- Positivity of the inverse Cole-Hopf transform `w(z, t)` when `w_m(t) > 0`. -/
theorem inverseColeHopfTransform_pos (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ) (hwm : 0 < w_m t) :
    0 < inverseColeHopfTransform σ w_m x s z t := by
  rw [inverseColeHopfTransform_apply]
  exact mul_pos hwm (Real.exp_pos _)

/-- Non-vanishing of the inverse Cole-Hopf transform `w(z, t)` when `w_m(t) ≠ 0`. -/
theorem inverseColeHopfTransform_ne_zero (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ) (hwm : w_m t ≠ 0) :
    inverseColeHopfTransform σ w_m x s z t ≠ 0 := by
  rw [inverseColeHopfTransform_apply]
  exact mul_ne_zero hwm (Real.exp_ne_zero _)

/-- Boundary evaluation `w(s(t), t) = w_m(t)` of the inverse Cole-Hopf transform
(`main.tex:264`). -/
theorem inverseColeHopfTransform_eval_s (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    inverseColeHopfTransform σ w_m x s (s t) t = w_m t := by
  rw [inverseColeHopfTransform_apply, intervalIntegral.integral_same,
    mul_zero, Real.exp_zero, mul_one]

private theorem hasDerivAt_integral_lower_limit {x : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {z t : ℝ}
    (hx_int : IntervalIntegrable (fun η ↦ x η t) volume (s t) z)
    (hx_nhds : ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V) :
    HasDerivAt (fun ξ ↦ ∫ η in ξ..(s t), x η t) (-x z t) z := by
  rcases hx_nhds with ⟨V, hV_open, hzV, hx_V⟩
  have h_upper : HasDerivAt (fun ξ ↦ ∫ η in (s t)..ξ, x η t) (x z t) z :=
    (intervalIntegral.integral_hasStrictDerivAt_right hx_int
      (hx_V.stronglyMeasurableAtFilter hV_open z hzV)
      (hx_V.continuousAt (hV_open.mem_nhds hzV))).hasDerivAt
  have h_neg := h_upper.neg
  convert h_neg using 1
  ext ξ
  exact intervalIntegral.integral_symm (s t) ξ

private theorem hasDerivAt_inverseColeHopfTransform_space (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hx_int : IntervalIntegrable (fun η ↦ x η t) volume (s t) z)
    (hx_nhds : ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V) :
    HasDerivAt (fun ξ ↦ inverseColeHopfTransform σ w_m x s ξ t)
      (-(σ / 2) * inverseColeHopfTransform σ w_m x s z t * x z t) z := by
  have h_int := hasDerivAt_integral_lower_limit hx_int hx_nhds
  have h_exp := ((h_int.const_mul (σ / 2)).exp).const_mul (w_m t)
  convert h_exp using 1
  · ext ξ
    rw [inverseColeHopfTransform_apply]
  · rw [inverseColeHopfTransform_apply]
    ring

/-- First identity of (5) (`\label{aux21}`, `main.tex:246`): first spatial derivative of the
inverse Cole-Hopf transform: `w_z(z, t) = -(σ / 2) * w(z, t) * x(z, t)`. -/
theorem inverseColeHopfTransform_partialSpace (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hx_int : IntervalIntegrable (fun η ↦ x η t) volume (s t) z)
    (hx_nhds : ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V) :
    partialSpace (inverseColeHopfTransform σ w_m x s) z t =
      -(σ / 2) * inverseColeHopfTransform σ w_m x s z t * x z t := by
  rw [partialSpace_apply]
  exact (hasDerivAt_inverseColeHopfTransform_space σ w_m x s z t hx_int hx_nhds).deriv

private theorem hasDerivAt_inverseColeHopfTransform_space2 (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hx_int : IntervalIntegrable (fun η ↦ x η t) volume (s t) z)
    (hx_nhds : ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V)
    (hx_diff : DifferentiableAt ℝ (fun ξ ↦ x ξ t) z) :
    HasDerivAt (fun ξ ↦ partialSpace (inverseColeHopfTransform σ w_m x s) ξ t)
      (inverseColeHopfTransform σ w_m x s z t *
        ((σ ^ 2 / 4) * (x z t) ^ 2 - (σ / 2) * partialSpace x z t)) z := by
  rcases hx_nhds with ⟨V, hV_open, hzV, hx_V⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hV_open z hzV
  have h_ev : (fun ξ ↦ partialSpace (inverseColeHopfTransform σ w_m x s) ξ t) =ᶠ[𝓝 z]
      fun ξ ↦ -(σ / 2) * inverseColeHopfTransform σ w_m x s ξ t * x ξ t := by
    filter_upwards [Metric.ball_mem_nhds z hδ_pos] with ξ hξ
    have hint_zξ : IntervalIntegrable (fun η ↦ x η t) volume z ξ := by
      have h_sub : uIcc z ξ ⊆ Metric.ball z δ := fun η hη ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hξ ⊢
        rcases mem_uIcc.mp hη with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith [le_abs_self (ξ - z)]
        · rw [abs_of_nonpos (sub_nonpos.mpr h2)]; linarith [neg_le_abs (ξ - z)]
      exact (hx_V.mono (h_sub.trans hδ)).intervalIntegrable
    exact inverseColeHopfTransform_partialSpace σ w_m x s ξ t (hx_int.trans hint_zξ)
      ⟨Metric.ball z δ, Metric.isOpen_ball, hξ, hx_V.mono hδ⟩
  have hw_deriv := hasDerivAt_inverseColeHopfTransform_space σ w_m x s z t hx_int
    ⟨V, hV_open, hzV, hx_V⟩
  have h_prod := (hw_deriv.const_mul (-(σ / 2))).fun_mul (hasDerivAt_partialSpace hx_diff)
  refine (h_prod.congr_of_eventuallyEq h_ev).congr_deriv ?_; ring

/-- Second identity of (5) (`\label{aux21}`, `main.tex:247`): second spatial derivative of the
inverse Cole-Hopf transform:
`w_{zz}(z, t) = w(z, t) * ((σ^2 / 4) * x(z, t)^2 - (σ / 2) * x_z(z, t))`. -/
theorem inverseColeHopfTransform_partialSpace2 (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hx_int : IntervalIntegrable (fun η ↦ x η t) volume (s t) z)
    (hx_nhds : ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V)
    (hx_diff : DifferentiableAt ℝ (fun ξ ↦ x ξ t) z) :
    partialSpace2 (inverseColeHopfTransform σ w_m x s) z t =
      inverseColeHopfTransform σ w_m x s z t *
        ((σ ^ 2 / 4) * (x z t) ^ 2 - (σ / 2) * partialSpace x z t) := by
  rw [partialSpace2_apply,
    show deriv (fun ξ ↦ inverseColeHopfTransform σ w_m x s ξ t) =
      fun ξ ↦ partialSpace (inverseColeHopfTransform σ w_m x s) ξ t from
        funext fun ξ ↦ (partialSpace_apply _ ξ t).symm]
  exact (hasDerivAt_inverseColeHopfTransform_space2 σ w_m x s z t hx_int hx_nhds hx_diff).deriv

private theorem hasDerivAt_inverseColeHopfTransform_time (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hwm_ne : w_m t ≠ 0) (hwm_diff : DifferentiableAt ℝ w_m t)
    (h_leibniz : HasDerivAt (fun τ ↦ ∫ ξ in z..(s τ), x ξ τ)
      ((∫ ξ in z..(s t), partialTime x ξ t) + x (s t) t * deriv s t) t) :
    HasDerivAt (fun τ ↦ inverseColeHopfTransform σ w_m x s z τ)
      (inverseColeHopfTransform σ w_m x s z t *
        (deriv w_m t / w_m t + (σ / 2) * (∫ ξ in z..(s t), partialTime x ξ t) +
          (σ / 2) * x (s t) t * deriv s t)) t := by
  have h3 := hwm_diff.hasDerivAt.mul (h_leibniz.const_mul (σ / 2)).exp
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_apply]; exact inverseColeHopfTransform_apply σ w_m x s z τ
  · rw [inverseColeHopfTransform_apply]; field_simp [hwm_ne]; ring

/-- Third identity of (5) (`\label{aux21}`, `main.tex:248`): time derivative of the inverse
Cole-Hopf transform:
`w_t = w * (w_m' / w_m + (σ / 2) * ∫ ξ in z..s(t), x_t(ξ, t) dξ + (σ / 2) * x(s(t), t) * s')`. -/
theorem inverseColeHopfTransform_partialTime (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hwm_ne : w_m t ≠ 0) (hwm_diff : DifferentiableAt ℝ w_m t)
    (h_leibniz : HasDerivAt (fun τ ↦ ∫ ξ in z..(s τ), x ξ τ)
      ((∫ ξ in z..(s t), partialTime x ξ t) + x (s t) t * deriv s t) t) :
    partialTime (inverseColeHopfTransform σ w_m x s) z t =
      inverseColeHopfTransform σ w_m x s z t *
        (deriv w_m t / w_m t + (σ / 2) * (∫ ξ in z..(s t), partialTime x ξ t) +
          (σ / 2) * x (s t) t * deriv s t) := by
  rw [partialTime_apply]
  exact (hasDerivAt_inverseColeHopfTransform_time σ w_m x s z t hwm_ne hwm_diff h_leibniz).deriv

/-- Integral identity (6) (`\label{aux22}`, `main.tex:252-257`): integrating Burgers' equation
`x_t = x_{zz} - σ * x * x_z` over `[z, s(t)]` yields
`∫ ξ in z..s(t), x_t(ξ, t) = x_z(s(t), t) - x_z(z, t) - (σ / 2) * (x(s(t), t)^2 - x(z, t)^2)`. -/
theorem burgers_integral_identity_aux22 (σ : ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (h_burgers : ∀ ξ ∈ uIcc z (s t),
      partialTime x ξ t = partialSpace2 x ξ t - σ * x ξ t * partialSpace x ξ t)
    (hd_x : ∀ ξ ∈ uIcc z (s t), DifferentiableAt ℝ (fun η ↦ x η t) ξ)
    (hd_xz : ∀ ξ ∈ uIcc z (s t), DifferentiableAt ℝ (fun η ↦ partialSpace x η t) ξ)
    (hint_xt : IntervalIntegrable (fun ξ ↦ partialTime x ξ t) volume z (s t)) :
    (∫ ξ in z..(s t), partialTime x ξ t) =
      partialSpace x (s t) t - partialSpace x z t -
        (σ / 2) * (x (s t) t) ^ 2 + (σ / 2) * (x z t) ^ 2 := by
  have h_antideriv : ∀ ξ ∈ uIcc z (s t),
      HasDerivAt (fun η ↦ partialSpace x η t - (σ / 2) * (x η t) ^ 2)
        (partialTime x ξ t) ξ := fun ξ hξ ↦ by
    have h2 := hasDerivAt_partialSpace (hd_x ξ hξ)
    have h3 : HasDerivAt (fun η ↦ (x η t) ^ 2)
        (partialSpace x ξ t * x ξ t + x ξ t * partialSpace x ξ t) ξ := by
      simpa only [sq] using h2.fun_mul h2
    convert (hasDerivAt_partialSpace2 (hd_xz ξ hξ)).sub (h3.const_mul (σ / 2)) using 1
    rw [h_burgers ξ hξ]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_antideriv hint_xt]; ring

/-- Open-interval version of (6) (`\label{aux22}`, `main.tex:252-257`) for `z < s(t)`, requiring
only continuity of `x` and `x_z` on `[z, s(t)]` and Burgers' equation on `(z, s(t))`. -/
theorem burgers_integral_identity_aux22_Ioo (σ : ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hzs : z < s t)
    (hx_cont : ContinuousOn (fun η ↦ x η t) (Icc z (s t)))
    (hxz_cont : ContinuousOn (fun η ↦ partialSpace x η t) (Icc z (s t)))
    (h_burgers : ∀ ξ ∈ Ioo z (s t),
      partialTime x ξ t = partialSpace2 x ξ t - σ * x ξ t * partialSpace x ξ t)
    (hd_x : ∀ ξ ∈ Ioo z (s t), DifferentiableAt ℝ (fun η ↦ x η t) ξ)
    (hd_xz : ∀ ξ ∈ Ioo z (s t), DifferentiableAt ℝ (fun η ↦ partialSpace x η t) ξ)
    (hint_xt : IntervalIntegrable (fun ξ ↦ partialTime x ξ t) volume z (s t)) :
    (∫ ξ in z..(s t), partialTime x ξ t) =
      partialSpace x (s t) t - partialSpace x z t -
        (σ / 2) * (x (s t) t) ^ 2 + (σ / 2) * (x z t) ^ 2 := by
  have h_cont : ContinuousOn (fun η ↦ partialSpace x η t - (σ / 2) * (x η t) ^ 2)
      (Icc z (s t)) :=
    hxz_cont.sub ((continuousOn_const (c := σ / 2)).mul (hx_cont.pow 2))
  have h_antideriv : ∀ ξ ∈ Ioo z (s t),
      HasDerivAt (fun η ↦ partialSpace x η t - (σ / 2) * (x η t) ^ 2)
        (partialTime x ξ t) ξ := fun ξ hξ ↦ by
    have h2 := hasDerivAt_partialSpace (hd_x ξ hξ)
    have h3 : HasDerivAt (fun η ↦ (x η t) ^ 2)
        (partialSpace x ξ t * x ξ t + x ξ t * partialSpace x ξ t) ξ := by
      simpa only [sq] using h2.fun_mul h2
    convert (hasDerivAt_partialSpace2 (hd_xz ξ hξ)).sub (h3.const_mul (σ / 2)) using 1
    rw [h_burgers ξ hξ]; ring
  rw [integral_eq_sub_of_hasDerivAt_Ioo hzs h_cont h_antideriv hint_xt]; ring

/-- Theorem 2.3 (`main.tex:231-270`): if `(x, s)` is a solution to the Burgers moving boundary
problem `(P_2)` such that `x_z` is continuous on the closed slices `0 ≤ z ≤ s(t)` and `x, x_t`
are `C^1`-in-time on an open neighborhood of each `[0, s(t)] × {t}`, then
`w = inverseColeHopfTransform σ w_m x s` together with `s` is a solution to the Dirichlet Stefan
problem `(P_1)` (proving the Leibniz integral rule and Burgers FTC on `[z, s(t)]`). -/
theorem theorem_2_3_inverse_coleHopf {σ : ℝ} {L v w_m : ℝ → ℝ}
    {x : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hσ : 0 < σ)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP2 : IsProblemP2Solution σ L v w_m x s)
    (hxz_cont_slice : ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s))
    (hx_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ),
      IsOpen U ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry x) U ∧
      ContinuousOn (Function.uncurry (partialTime x)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2) :
    IsProblemP1Solution L v w_m (inverseColeHopfTransform σ w_m x s) s := by
  rcases isProblemP2Solution_iff.mp hP2 with
    ⟨hs_pos, hs_diff, hx_reg, h3a, h3b, h3c, h3d, hs_zero⟩
  rcases isClassicalHeatRegOn_iff.mp hx_reg with
    ⟨hx_cont_D, hxz_cont_D, _, _, hx_diff_D⟩
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hx_cont_slice : ContinuousOn (Function.uncurry x) (closedMovingSlice s) := fun p hp ↦ by
    have hpS := mem_closedMovingSlice_iff.mp hp
    obtain ⟨U, hU_open, hU_sub, hx_U, _, _⟩ := hx_open p.2 hpS.1
    exact (hx_U.continuousAt (hU_open.mem_nhds (hU_sub ⟨⟨hpS.2.1, hpS.2.2⟩,
      rfl⟩))).continuousWithinAt
  have hx_slice_data : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
      IntervalIntegrable (fun η ↦ x η t) volume (s t) z ∧
      ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V := fun z t ht hz0 hzs ↦ by
    obtain ⟨U, hU_open, hU_sub, hx_U, _, _⟩ := hx_open t ht
    let V : Set ℝ := {η : ℝ | (η, t) ∈ U}
    have hx_V : ContinuousOn (fun η ↦ x η t) V :=
      hx_U.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hη ↦ hη
    have hsub_V : uIcc (s t) z ⊆ V := fun η hη ↦
      hU_sub ⟨uIcc_subset_Icc ⟨(hs_pos t ht).le, le_rfl⟩ ⟨hz0, hzs⟩ hη, rfl⟩
    exact ⟨(hx_V.mono hsub_V).intervalIntegrable, V,
      hU_open.preimage (continuous_id.prodMk continuous_const), hU_sub ⟨⟨hz0, hzs⟩, rfl⟩, hx_V⟩
  have h_leibniz : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
      HasDerivAt (fun τ ↦ ∫ ξ in z..(s τ), x ξ τ)
        ((∫ ξ in z..(s t), partialTime x ξ t) + x (s t) t * deriv s t) t := fun z t ht hz0 hzs ↦ by
    obtain ⟨U, hU_open, hU_sub, hx_U, hxt_U, hxt_diff_U⟩ := hx_open t ht
    refine (hasDerivAt_intervalIntegral_moving_right hU_open
      (fun q hq ↦ hU_sub ⟨uIcc_subset_Icc ⟨hz0, hzs⟩ ⟨(hs_pos t ht).le, le_rfl⟩ hq.1, hq.2⟩)
      (hs_diff t ht).hasDerivAt hx_U hxt_U
      (fun q hq ↦ hasDerivAt_partialTime (hxt_diff_U q hq))).congr_deriv ?_; ring
  have hw_heat : ∀ z t, 0 < t → 0 < z → z < s t →
      partialSpace2 (inverseColeHopfTransform σ w_m x s) z t =
        partialTime (inverseColeHopfTransform σ w_m x s) z t := fun z t ht hz0 hzs ↦ by
    have hwm_ne := hAdm.wm_ne_zero ht
    have hD : (z, t) ∈ movingDomain s := mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩
    have ⟨hint_z, hnhds_z⟩ := hx_slice_data z t ht hz0.le hzs.le
    obtain ⟨U, _, hU_sub, _, hxt_U, _⟩ := hx_open t ht
    have hx_Icc : ContinuousOn (fun η ↦ x η t) (Icc z (s t)) :=
      hx_cont_slice.comp (continuousOn_id.prodMk continuousOn_const) fun _ hη ↦
        mem_closedMovingSlice_iff.mpr ⟨ht, le_trans hz0.le hη.1, hη.2⟩
    have hxz_Icc : ContinuousOn (fun η ↦ partialSpace x η t) (Icc z (s t)) :=
      hxz_cont_slice.comp (continuousOn_id.prodMk continuousOn_const) fun _ hη ↦
        mem_closedMovingSlice_iff.mpr ⟨ht, le_trans hz0.le hη.1, hη.2⟩
    have hint_xt : IntervalIntegrable (fun η ↦ partialTime x η t) volume z (s t) :=
      (hxt_U.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hη ↦
        hU_sub ⟨uIcc_subset_Icc ⟨hz0.le, hzs.le⟩ ⟨(hs_pos t ht).le, le_rfl⟩ hη,
          rfl⟩).intervalIntegrable
    have h_int := burgers_integral_identity_aux22_Ioo σ x s z t hzs hx_Icc hxz_Icc
      (fun ξ hξ ↦ h3a ξ t ht (lt_trans hz0 hξ.1) hξ.2)
      (fun ξ hξ ↦ (hx_diff_D (ξ, t) (mem_movingDomain_iff.mpr ⟨ht, lt_trans hz0 hξ.1, hξ.2⟩)).1)
      (fun ξ hξ ↦ (hx_diff_D (ξ, t) (mem_movingDomain_iff.mpr ⟨ht, lt_trans hz0 hξ.1, hξ.2⟩)).2.2)
      hint_xt
    rw [inverseColeHopfTransform_partialSpace2 σ w_m x s z t hint_z hnhds_z (hx_diff_D (z, t) hD).1,
      inverseColeHopfTransform_partialTime σ w_m x s z t hwm_ne
        (hAdm.differentiableAt_wm ht) (h_leibniz z t ht hz0.le hzs.le),
      h_int, (h3c t ht).2, h3b t ht]
    field_simp [hσ_ne, hwm_ne, hAdm.L_ne_zero ht]; ring
  have hw_reg : IsClassicalHeatRegOn (inverseColeHopfTransform σ w_m x s) (movingDomain s) := by
    let w := inverseColeHopfTransform σ w_m x s
    have hw_cont : ContinuousOn (Function.uncurry w) (movingDomain s) := by
      have hint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in p.1..(s p.2), x ξ p.2)
          (movingDomain s) :=
        (continuousOn_intervalIntegral_moving_left continuousOn_const
          (fun t ht ↦ (hs_diff t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hs_pos t ht).le)
          (hx_cont_slice.mono fun _ hq ↦ mem_closedMovingSlice_iff.mpr hq)).mono fun _ hp ↦
            have hpM := mem_movingDomain_iff.mp hp; ⟨hpM.1, hpM.2.1.le, hpM.2.2.le⟩
      have hwm_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w_m p.2) (movingDomain s) :=
        hAdm.continuousOn_wm.comp continuous_snd.continuousOn
          fun _ hp ↦ (mem_movingDomain_iff.mp hp).1
      rw [show Function.uncurry w =
          fun p : ℝ × ℝ ↦ w_m p.2 * Real.exp ((σ / 2) * ∫ ξ in p.1..(s p.2), x ξ p.2) from
        funext fun ⟨z, t⟩ ↦ inverseColeHopfTransform_apply σ w_m x s z t]
      exact hwm_cont.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := σ / 2)).mul hint_cont))
    have hwz_cont : ContinuousOn (Function.uncurry (partialSpace w)) (movingDomain s) :=
      (((continuousOn_const (c := -(σ / 2))).mul hw_cont).mul hx_cont_D).congr fun p hp ↦ by
        have hpM := mem_movingDomain_iff.mp hp
        have ⟨hint_z, hnhds_z⟩ := hx_slice_data p.1 p.2 hpM.1 hpM.2.1.le hpM.2.2.le
        rw [Function.uncurry_apply_pair]; dsimp only [Pi.mul_apply]
        exact inverseColeHopfTransform_partialSpace σ w_m x s p.1 p.2 hint_z hnhds_z
    have hwzz_cont : ContinuousOn (Function.uncurry (partialSpace2 w)) (movingDomain s) :=
      (hw_cont.mul (((continuousOn_const (c := σ ^ 2 / 4)).mul (hx_cont_D.pow 2)).sub
        ((continuousOn_const (c := σ / 2)).mul hxz_cont_D))).congr fun p hp ↦ by
        have hpM := mem_movingDomain_iff.mp hp
        have ⟨hint_z, hnhds_z⟩ := hx_slice_data p.1 p.2 hpM.1 hpM.2.1.le hpM.2.2.le
        rw [Function.uncurry_apply_pair]; dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
        exact inverseColeHopfTransform_partialSpace2 σ w_m x s p.1 p.2 hint_z hnhds_z
          (hx_diff_D p hp).1
    have hwt_cont : ContinuousOn (Function.uncurry (partialTime w)) (movingDomain s) :=
      hwzz_cont.congr fun p hp ↦
        have hpM := mem_movingDomain_iff.mp hp
        (hw_heat p.1 p.2 hpM.1 hpM.2.1 hpM.2.2).symm
    refine isClassicalHeatRegOn_iff.mpr ⟨hw_cont, hwz_cont, hwt_cont, hwzz_cont, fun p hp ↦ ?_⟩
    have hpM := mem_movingDomain_iff.mp hp
    have ⟨hint_z, hnhds_z⟩ := hx_slice_data p.1 p.2 hpM.1 hpM.2.1.le hpM.2.2.le
    exact ⟨(hasDerivAt_inverseColeHopfTransform_space σ w_m x s p.1 p.2 hint_z
        hnhds_z).differentiableAt,
      (hasDerivAt_inverseColeHopfTransform_time σ w_m x s p.1 p.2 (hAdm.wm_ne_zero hpM.1)
        (hAdm.differentiableAt_wm hpM.1)
        (h_leibniz p.1 p.2 hpM.1 hpM.2.1.le hpM.2.2.le)).differentiableAt,
      (hasDerivAt_inverseColeHopfTransform_space2 σ w_m x s p.1 p.2 hint_z hnhds_z
        (hx_diff_D p hp).1).differentiableAt⟩
  rw [isProblemP1Solution_iff]
  refine ⟨hs_pos, hs_diff, hw_reg, hw_heat, fun t ht ↦ ?_, fun _ _ ↦
    inverseColeHopfTransform_eval_s σ w_m x s _, fun t ht ↦ ?_, hs_zero⟩
  · have ⟨hint_s, hnhds_s⟩ := hx_slice_data (s t) t ht (hs_pos t ht).le le_rfl
    refine ⟨(hasDerivAt_inverseColeHopfTransform_space σ w_m x s (s t) t hint_s
        hnhds_s).differentiableAt, ?_⟩
    rw [inverseColeHopfTransform_partialSpace σ w_m x s (s t) t hint_s hnhds_s,
      inverseColeHopfTransform_eval_s, h3b t ht]
    field_simp [hσ_ne, hAdm.wm_ne_zero ht]
  · rw [inverseColeHopfTransform_apply, (h3d t ht).2]
    rw [show (σ / 2) * ((2 / σ) * Real.log (v t / w_m t)) = Real.log (v t / w_m t) by
        field_simp [hσ_ne],
      Real.exp_log (hAdm.v_div_wm_pos ht), mul_div_cancel₀ _ (hAdm.wm_ne_zero ht)]

/-! ### 3. Round-Trip Inversions, Remark 2.4, and Remark 2.5 (`main.tex:271-283`) -/

/-- Round-trip inversion 1: applying `coleHopfTransform σ` to
`inverseColeHopfTransform σ w_m x s` recovers `x(z, t)`. -/
theorem coleHopfTransform_inverseColeHopfTransform (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hσ : σ ≠ 0)
    (hwm : w_m t ≠ 0)
    (hx_int : IntervalIntegrable (fun η ↦ x η t) volume (s t) z)
    (hx_nhds : ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V) :
    coleHopfTransform σ (inverseColeHopfTransform σ w_m x s) z t = x z t := by
  have hw_ne := inverseColeHopfTransform_ne_zero σ w_m x s z t hwm
  rw [coleHopfTransform_apply,
    inverseColeHopfTransform_partialSpace σ w_m x s z t hx_int hx_nhds]
  field_simp [hσ, hw_ne]

/-- Round-trip inversion 2: applying `inverseColeHopfTransform σ w_m` to
`coleHopfTransform σ w` recovers `w(z, t)`. -/
theorem inverseColeHopfTransform_coleHopfTransform (σ : ℝ) (w_m : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ)
    (hσ : σ ≠ 0)
    (hw_pos : 0 < w z t)
    (hwm_pos : 0 < w_m t)
    (hws : w (s t) t = w_m t)
    (hw_ne : ∀ ξ ∈ uIcc z (s t), w ξ t ≠ 0)
    (hd_w : ∀ ξ ∈ uIcc z (s t), DifferentiableAt ℝ (fun η ↦ w η t) ξ)
    (hint : IntervalIntegrable (fun ξ ↦ coleHopfTransform σ w ξ t) volume z (s t)) :
    inverseColeHopfTransform σ w_m (coleHopfTransform σ w) s z t = w z t := by
  have h_deriv : ∀ ξ ∈ uIcc z (s t),
      HasDerivAt (fun η ↦ -(2 / σ) * Real.log (w η t))
        (coleHopfTransform σ w ξ t) ξ := by
    intro ξ hξ
    have h1 := hasDerivAt_partialSpace (hd_w ξ hξ)
    rw [coleHopfTransform_apply]
    exact (h1.log (hw_ne ξ hξ)).const_mul (-(2 / σ))
  rw [inverseColeHopfTransform_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hint, hws]
  have h_alg : (σ / 2) * (-(2 / σ) * Real.log (w_m t) - -(2 / σ) * Real.log (w z t)) =
      Real.log (w z t / w_m t) := by
    rw [Real.log_div (ne_of_gt hw_pos) (ne_of_gt hwm_pos)]
    field_simp [hσ]
    ring
  rw [h_alg, Real.exp_log (div_pos hw_pos hwm_pos),
    mul_div_cancel₀ _ (ne_of_gt hwm_pos)]

/-- Remark 2.4 (`\label{signo x}`, `main.tex:271-274`): when `σ > 0`, `w(z, t) > 0`, and
`w_z(z, t) ≤ 0` (as established by Lemma 2.1), the Cole-Hopf variable
`x(z, t) = -(2 / σ) * (w_z(z, t) / w(z, t))` satisfies `x(z, t) ≥ 0`. -/
theorem remark_2_4_signo_x {σ : ℝ} {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hσ : 0 < σ) (hw : 0 < w z t) (hwz : partialSpace w z t ≤ 0) :
    0 ≤ coleHopfTransform σ w z t := by
  rw [coleHopfTransform_apply]
  have h1 : 0 ≤ -partialSpace w z t / w z t :=
    div_nonneg (neg_nonneg.mpr hwz) (le_of_lt hw)
  have h2 : 0 ≤ 2 / σ := div_nonneg zero_le_two (le_of_lt hσ)
  convert mul_nonneg h2 h1 using 1
  ring

/-- Remark 2.4 (`\label{signo x}`, `main.tex:271-274`) combined with Lemma 2.1 on `D_T ∪ B_T`:
under the hypotheses of `lemma_2_1_signos` and `σ > 0`, `coleHopfTransform σ w p.1 p.2 ≥ 0` for
all `p ∈ D_T ∪ B_T`. -/
theorem remark_2_4_signo_x_on_domain {σ : ℝ} {L v w_m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {T : ℝ}
    (hσ : 0 < σ)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont : ContinuousOn s (Ico 0 T))
    (hwm0 : 0 < w_m 0)
    (hw00 : w 0 0 = v 0)
    (hw_cont : ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hwz_cont : ContinuousOn (Function.uncurry (partialSpace w))
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hd_zzz : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1)
    (hd_zt : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun τ ↦ partialSpace w p.1 τ) p.2)
    (h_heat_wz : ∀ p ∈ boundedMovingDomain s T,
      partialSpace2 (partialSpace w) p.1 p.2 = partialTime (partialSpace w) p.1 p.2)
    (hwz0 : ∀ t, 0 ≤ t → t < T → partialSpace w 0 t ≤ 0)
    (hwzs : ∀ t, 0 ≤ t → t < T → partialSpace w (s t) t ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ boundedMovingDomain s T ∪ parabolicBoundary s T) :
    0 ≤ coleHopfTransform σ w p.1 p.2 := by
  rcases lemma_2_1_signos hAdm hP1 hs_cont hwm0 hw00 hw_cont hwz_cont hd_zzz hd_zt
    h_heat_wz hwz0 hwzs hp with ⟨hw, hwz⟩
  exact remark_2_4_signo_x hσ hw hwz

/-- First differential relation (5a) of Remark 2.5 (`\label{RT}`, `\label{dx}`,
`main.tex:276-279`): when `x` satisfies Burgers' equation (3a) `x_t = x_{zz} - σ * x * x_z`, the
total differential `dx = x_z * dz + x_t * dt` takes the form
`dx = x_z * dz + (x_{zz} - σ * x * x_z) * dt`. -/
theorem remark_2_5_differential_dx {σ : ℝ} {x : ℝ → ℝ → ℝ} {z t dx dz dt : ℝ}
    (h_burgers : partialTime x z t = partialSpace2 x z t - σ * x z t * partialSpace x z t)
    (h_total : dx = partialSpace x z t * dz + partialTime x z t * dt) :
    dx = partialSpace x z t * dz +
      (partialSpace2 x z t - σ * x z t * partialSpace x z t) * dt := by
  rw [h_total, h_burgers]

/-- Second differential relation (5b) of Remark 2.5 (`\label{RT}`, `\label{dz}`,
`main.tex:280-282`): when `x_z(z, t) ≠ 0` and `x` satisfies Burgers' equation (3a), the reciprocal
differential form is `dz = (1 / x_z) * dx - (1 / x_z) * (x_{zz} - σ * x * x_z) * dt`. -/
theorem remark_2_5_reciprocal_dz {σ : ℝ} {x : ℝ → ℝ → ℝ} {z t dx dz dt : ℝ}
    (hxz : partialSpace x z t ≠ 0)
    (h_burgers : partialTime x z t = partialSpace2 x z t - σ * x z t * partialSpace x z t)
    (h_total : dx = partialSpace x z t * dz + partialTime x z t * dt) :
    dz = (1 / partialSpace x z t) * dx -
      (1 / partialSpace x z t) *
        (partialSpace2 x z t - σ * x z t * partialSpace x z t) * dt := by
  have hdx := remark_2_5_differential_dx h_burgers h_total
  rw [hdx]
  field_simp [hxz]
  ring

/-- Equivalence between the forward differential relation (5a) (`\label{dx}`) and the reciprocal
differential relation (5b) (`\label{dz}`) of Remark 2.5 when `x_z(z, t) ≠ 0`. -/
theorem remark_2_5_differential_dx_iff_reciprocal_dz {σ : ℝ} {x : ℝ → ℝ → ℝ} {z t dx dz dt : ℝ}
    (hxz : partialSpace x z t ≠ 0) :
    dx = partialSpace x z t * dz +
        (partialSpace2 x z t - σ * x z t * partialSpace x z t) * dt ↔
      dz = (1 / partialSpace x z t) * dx -
        (1 / partialSpace x z t) *
          (partialSpace2 x z t - σ * x z t * partialSpace x z t) * dt := by
  constructor
  · intro hdx
    rw [hdx]
    field_simp [hxz]
    ring
  · intro hdz
    rw [hdz]
    field_simp [hxz]
    ring

/-! ### 4. Non-Vacuity Witnesses (Exponential and Heat-Kernel Models) -/

private theorem hasDerivAt_exp_sub_space (z t : ℝ) :
    HasDerivAt (fun ξ ↦ Real.exp (t - ξ)) (-Real.exp (t - z)) z := by
  have h1 : HasDerivAt (fun ξ ↦ t - ξ) (0 - 1) z :=
    (hasDerivAt_const z t).sub (hasDerivAt_id' z)
  convert h1.exp using 1; ring

private theorem hasDerivAt_exp_sub_time (z t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (τ - z)) (Real.exp (t - z)) t := by
  have h1 : HasDerivAt (fun τ ↦ τ - z) (1 - 0) t :=
    (hasDerivAt_id' t).sub (hasDerivAt_const t z)
  convert h1.exp using 1; ring

private theorem expModel_partialSpace (z t : ℝ) :
    partialSpace (fun ξ τ ↦ Real.exp (τ - ξ)) z t = -Real.exp (t - z) := by
  rw [partialSpace_apply]; exact (hasDerivAt_exp_sub_space z t).deriv

private theorem expModel_partialSpace2 (z t : ℝ) :
    partialSpace2 (fun ξ τ ↦ Real.exp (τ - ξ)) z t = Real.exp (t - z) := by
  rw [partialSpace2_apply,
    show deriv (fun ξ ↦ Real.exp (t - ξ)) = fun ξ ↦ -Real.exp (t - ξ) from
      funext fun ξ ↦ (hasDerivAt_exp_sub_space ξ t).deriv]
  have hneg := (hasDerivAt_exp_sub_space z t).neg
  rw [neg_neg] at hneg
  exact hneg.deriv

private theorem expModel_partialTime (z t : ℝ) :
    partialTime (fun ξ τ ↦ Real.exp (τ - ξ)) z t = Real.exp (t - z) := by
  rw [partialTime_apply]; exact (hasDerivAt_exp_sub_time z t).deriv

/-- Exact closed-form model solution `w(z, t) = exp(t - z)` with moving boundary `s(t) = t` and
coefficients `L(t) = 1`, `v(t) = exp t`, `w_m(t) = 1`: satisfies `(P_1)` and transforms under
`coleHopfTransform σ` to the constant Burgers solution `x(z, t) = 2 / σ` satisfying `(P_2)`. -/
theorem isProblemP1Solution_exp_model :
    IsProblemP1Solution (fun _ ↦ 1) Real.exp (fun _ ↦ 1)
      (fun z t ↦ Real.exp (t - z)) (fun t ↦ t) := by
  have hw_cont : Continuous (fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1)) := by fun_prop
  have hwz_cont : Continuous (Function.uncurry (partialSpace fun z t ↦ Real.exp (t - z))) := by
    rw [show Function.uncurry (partialSpace fun z t ↦ Real.exp (t - z)) =
        fun q : ℝ × ℝ ↦ -Real.exp (q.2 - q.1) from funext fun ⟨z, t⟩ ↦ expModel_partialSpace z t]
    fun_prop
  have hwt_cont : Continuous (Function.uncurry (partialTime fun z t ↦ Real.exp (t - z))) := by
    rw [show Function.uncurry (partialTime fun z t ↦ Real.exp (t - z)) =
        fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1) from funext fun ⟨z, t⟩ ↦ expModel_partialTime z t]
    fun_prop
  have hwzz_cont : Continuous (Function.uncurry (partialSpace2 fun z t ↦ Real.exp (t - z))) := by
    rw [show Function.uncurry (partialSpace2 fun z t ↦ Real.exp (t - z)) =
        fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1) from funext fun ⟨z, t⟩ ↦ expModel_partialSpace2 z t]
    fun_prop
  have hw_reg : IsClassicalHeatRegOn (fun z t ↦ Real.exp (t - z)) (movingDomain fun t ↦ t) := by
    refine isClassicalHeatRegOn_iff.mpr ⟨hw_cont.continuousOn, hwz_cont.continuousOn,
      hwt_cont.continuousOn, hwzz_cont.continuousOn, fun p _ ↦
        ⟨(hasDerivAt_exp_sub_space p.1 p.2).differentiableAt,
          (hasDerivAt_exp_sub_time p.1 p.2).differentiableAt, ?_⟩⟩
    rw [show (fun ξ ↦ partialSpace (fun z t ↦ Real.exp (t - z)) ξ p.2) =
        fun ξ ↦ -Real.exp (p.2 - ξ) from funext (expModel_partialSpace · p.2)]
    exact (hasDerivAt_exp_sub_space p.1 p.2).neg.differentiableAt
  rw [isProblemP1Solution_iff]
  exact ⟨fun _ ht ↦ ht, fun _ _ ↦ differentiableAt_id, hw_reg,
    fun z t _ _ _ ↦ by rw [expModel_partialSpace2, expModel_partialTime],
    fun t _ ↦ ⟨(hasDerivAt_exp_sub_space t t).differentiableAt, by
      rw [expModel_partialSpace, sub_self, Real.exp_zero, deriv_id'']; ring⟩,
    fun t _ ↦ by rw [sub_self, Real.exp_zero], fun t _ ↦ by rw [sub_zero], rfl⟩

/-- Non-vacuity of `theorem_2_2_theo_1_2`, `IsProblemP1Solution`, and `IsProblemP2Solution`:
the exponential model `w(z, t) = exp(t - z)` with `s(t) = t`, `L = 1`, `v = exp`, `w_m = 1`
satisfies all hypotheses of `theorem_2_2_theo_1_2`, yielding a solution of `(P_2)`. -/
theorem exists_problemP1_and_problemP2_solution {σ : ℝ} (hσ : 0 < σ) :
    ∃ (L v w_m : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧ (∀ t, 0 < t → 0 < s t) ∧
      IsProblemP1Solution L v w_m w s ∧
      IsProblemP2Solution σ L v w_m (coleHopfTransform σ w) s := by
  let w : ℝ → ℝ → ℝ := fun z t ↦ Real.exp (t - z)
  let s : ℝ → ℝ := fun t ↦ t
  have hw_cont : Continuous (Function.uncurry w) := by
    change Continuous fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1); fun_prop
  have hw_c2 : ∀ p : ℝ × ℝ, ContDiffAt ℝ 2 (Function.uncurry w) p := fun p ↦
    (Real.contDiff_exp.comp (contDiff_snd.sub contDiff_fst)).contDiffAt
  have hwz_cont : Continuous (Function.uncurry (partialSpace w)) := by
    rw [show Function.uncurry (partialSpace w) = fun q : ℝ × ℝ ↦ -Real.exp (q.2 - q.1) from
      funext fun ⟨z, t⟩ ↦ expModel_partialSpace z t]; fun_prop
  have hwzz_cont : Continuous (Function.uncurry (partialSpace2 w)) := by
    rw [show Function.uncurry (partialSpace2 w) = fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1) from
      funext fun ⟨z, t⟩ ↦ expModel_partialSpace2 z t]; fun_prop
  have hwt_cont : Continuous (Function.uncurry (partialTime w)) := by
    rw [show Function.uncurry (partialTime w) = fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1) from
      funext fun ⟨z, t⟩ ↦ expModel_partialTime z t]; fun_prop
  have hwzzz_cont : Continuous (Function.uncurry (partialSpace3 w)) := by
    rw [show Function.uncurry (partialSpace3 w) = fun q : ℝ × ℝ ↦ -Real.exp (q.2 - q.1) from by
      ext ⟨z, t⟩; dsimp only [Function.uncurry]; rw [partialSpace3_apply,
        show deriv (deriv (fun ξ ↦ w ξ t)) = fun ξ ↦ Real.exp (t - ξ) from
          funext fun ξ ↦ (partialSpace2_apply w ξ t).symm.trans (expModel_partialSpace2 ξ t)]
      exact (hasDerivAt_exp_sub_space z t).deriv]; fun_prop
  refine ⟨fun _ ↦ 1, Real.exp, fun _ ↦ 1, w, s,
    isAdmissibleStefanCoeffs_exp, fun _ ht ↦ ht, isProblemP1Solution_exp_model, ?_⟩
  exact theorem_2_2_theo_1_2 hσ isAdmissibleStefanCoeffs_exp isProblemP1Solution_exp_model
    continuous_id.continuousWithinAt (fun _ _ ↦ hw_cont.continuousOn) (fun p _ ↦ hw_c2 p)
    (fun p _ ↦ by
      rw [show (fun ξ ↦ partialSpace2 w ξ p.2) = fun ξ ↦ Real.exp (p.2 - ξ) from
        funext (expModel_partialSpace2 · p.2)]
      exact (hasDerivAt_exp_sub_space p.1 p.2).differentiableAt)
    hwzzz_cont.continuousOn hwz_cont.continuousOn
    (fun t _ ↦ (hw_c2 (s t, t)).differentiableAt (by simp))
    (fun t _ ↦ by
      rw [show (fun ξ ↦ partialSpace w ξ t) = fun ξ ↦ -Real.exp (t - ξ) from
        funext (expModel_partialSpace · t)]
      exact (hasDerivAt_exp_sub_space (s t) t).neg.differentiableAt)
    (fun _ _ ↦ hwzz_cont.continuousAt.continuousWithinAt)
    (fun _ _ ↦ hwt_cont.continuousAt.continuousWithinAt)

/-- Non-vacuity of `theorem_2_3_inverse_coleHopf`: the constant Burgers field `x(z, t) = 2 / σ`
with moving boundary `s(t) = t` and admissible coefficients `L = 1`, `v = exp`, `w_m = 1` satisfies
all hypotheses of Theorem 2.3 and maps via `inverseColeHopfTransform` to `w(z, t) = exp(t - z)`
solving `(P_1)`. -/
theorem exists_problemP2_to_problemP1_solution {σ : ℝ} (hσ : 0 < σ) :
    ∃ (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧
      IsProblemP2Solution σ L v w_m x s ∧
      IsProblemP1Solution L v w_m (inverseColeHopfTransform σ w_m x s) s := by
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  let x : ℝ → ℝ → ℝ := fun _ _ ↦ 2 / σ
  let s : ℝ → ℝ := fun t ↦ t
  have hx_space : ∀ z t, partialSpace x z t = 0 := fun z t ↦ by
    rw [partialSpace_apply]; exact deriv_const z (2 / σ)
  have hx_space2 : ∀ z t, partialSpace2 x z t = 0 := fun z t ↦ by
    rw [partialSpace2_apply,
      show deriv (fun ξ ↦ x ξ t) = fun _ ↦ 0 from funext fun ξ ↦ deriv_const ξ (2 / σ)]
    exact deriv_const z (0 : ℝ)
  have hx_time : ∀ z t, partialTime x z t = 0 := fun z t ↦ by
    rw [partialTime_apply]; exact deriv_const t (2 / σ)
  have h0z : Function.uncurry (partialSpace x) = fun _ : ℝ × ℝ ↦ (0 : ℝ) := by
    ext ⟨z, t⟩; exact hx_space z t
  have h0t : Function.uncurry (partialTime x) = fun _ : ℝ × ℝ ↦ (0 : ℝ) := by
    ext ⟨z, t⟩; exact hx_time z t
  have h0zz : Function.uncurry (partialSpace2 x) = fun _ : ℝ × ℝ ↦ (0 : ℝ) := by
    ext ⟨z, t⟩; exact hx_space2 z t
  have hx_reg : IsClassicalHeatRegOn x (movingDomain s) :=
    isClassicalHeatRegOn_iff.mpr ⟨continuous_const.continuousOn,
      by rw [h0z]; exact continuous_const.continuousOn,
      by rw [h0t]; exact continuous_const.continuousOn,
      by rw [h0zz]; exact continuous_const.continuousOn, fun p _ ↦
        ⟨differentiableAt_const _, differentiableAt_const _, by
          rw [show (fun ξ ↦ partialSpace x ξ p.2) = fun _ ↦ (0 : ℝ) from funext (hx_space · p.2)]
          exact differentiableAt_const _⟩⟩
  have hP2 : IsProblemP2Solution σ (fun _ ↦ 1) Real.exp (fun _ ↦ 1) x s := by
    rw [isProblemP2Solution_iff]
    exact ⟨fun _ ht ↦ ht, fun _ _ ↦ differentiableAt_id, hx_reg,
      fun z t _ _ _ ↦ by rw [hx_time, hx_space2, hx_space]; ring,
      fun t _ ↦ by dsimp only [x, s]; rw [deriv_id'']; field_simp [hσ_ne],
      fun t _ ↦ ⟨differentiableAt_const _, by rw [hx_space, deriv_const t (1 : ℝ)]; ring⟩,
      fun t _ ↦ ⟨intervalIntegrable_const, by
        dsimp only [x, s]; rw [intervalIntegral.integral_const (a := (0 : ℝ)) (b := t),
          smul_eq_mul, sub_zero, div_one, Real.log_exp]; ring⟩, rfl⟩
  exact ⟨fun _ ↦ 1, Real.exp, fun _ ↦ 1, x, s, isAdmissibleStefanCoeffs_exp, hP2,
    theorem_2_3_inverse_coleHopf hσ isAdmissibleStefanCoeffs_exp hP2
      (by rw [h0z]; exact continuous_const.continuousOn)
      fun _ _ ↦ ⟨univ, isOpen_univ, subset_univ _, continuous_const.continuousOn,
        by rw [h0t]; exact continuous_const.continuousOn, fun _ _ ↦ differentiableAt_const _⟩⟩

private noncomputable def heatKernelW (z t : ℝ) : ℝ :=
  (t + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * (t + 1)))

private theorem heatKernelW_pos {z t : ℝ} (ht : -1 < t) : 0 < heatKernelW z t :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)

private theorem heatKernelW_contDiffAt2 {p : ℝ × ℝ} (hp : -1 < p.2) :
    ContDiffAt ℝ 2 (Function.uncurry heatKernelW) p := by
  have hne : p.2 + 1 ≠ 0 := by linarith
  have h4ne : 4 * (p.2 + 1) ≠ 0 := by linarith
  have hq2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.2 + 1) p := contDiffAt_snd.add contDiffAt_const
  have hrpow : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (q.2 + 1) ^ (-(1 / 2 : ℝ))) p :=
    ContDiffAt.comp (g := fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) p
      (Real.contDiffAt_rpow_const_of_ne hne) hq2
  exact hrpow.mul ((((contDiffAt_fst.pow 2).neg).div (contDiffAt_const.mul hq2) h4ne).exp)

private theorem hasDerivAt_heatKernelW_space {z t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun ξ ↦ heatKernelW ξ t) ((-z / (2 * (t + 1))) * heatKernelW z t) z := by
  have hne : t + 1 ≠ 0 := by linarith
  have h_arg : HasDerivAt (fun ξ ↦ -ξ ^ 2 / (4 * (t + 1))) (-z / (2 * (t + 1))) z := by
    refine (((hasDerivAt_pow 2 z).neg).div_const (4 * (t + 1))).congr_deriv ?_
    field_simp [hne]; ring
  have hfn : (fun ξ ↦ heatKernelW ξ t) =
      fun ξ ↦ (t + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-ξ ^ 2 / (4 * (t + 1))) := rfl
  rw [hfn]
  refine ((h_arg.exp).const_mul ((t + 1) ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
  dsimp only [heatKernelW]; ring

private theorem heatKernelW_partialSpace {z t : ℝ} (ht : -1 < t) :
    partialSpace heatKernelW z t = (-z / (2 * (t + 1))) * heatKernelW z t := by
  rw [partialSpace_apply]; exact (hasDerivAt_heatKernelW_space ht).deriv

private theorem hasDerivAt_heatKernelW_space2 {z t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun ξ ↦ partialSpace heatKernelW ξ t)
      ((z ^ 2 / (4 * (t + 1) ^ 2) - 1 / (2 * (t + 1))) * heatKernelW z t) z := by
  have hne : t + 1 ≠ 0 := by linarith
  rw [show (fun ξ ↦ partialSpace heatKernelW ξ t) =
    fun ξ ↦ (-ξ / (2 * (t + 1))) * heatKernelW ξ t from funext fun _ ↦ heatKernelW_partialSpace ht]
  have h1 : HasDerivAt (fun ξ ↦ -ξ / (2 * (t + 1))) (-1 / (2 * (t + 1))) z := by
    simpa [neg_div] using ((hasDerivAt_id z).neg).div_const (2 * (t + 1))
  refine (h1.mul (hasDerivAt_heatKernelW_space ht)).congr_deriv ?_
  field_simp [hne]; ring

private theorem heatKernelW_partialSpace2 {z t : ℝ} (ht : -1 < t) :
    partialSpace2 heatKernelW z t =
      (z ^ 2 / (4 * (t + 1) ^ 2) - 1 / (2 * (t + 1))) * heatKernelW z t := by
  rw [partialSpace2_apply,
    show deriv (fun ξ ↦ heatKernelW ξ t) = fun ξ ↦ partialSpace heatKernelW ξ t from
      funext fun ξ ↦ (partialSpace_apply heatKernelW ξ t).symm]
  exact (hasDerivAt_heatKernelW_space2 ht).deriv

private theorem hasDerivAt_heatKernelW_space3 {z t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun ξ ↦ partialSpace2 heatKernelW ξ t)
      ((3 * z / (4 * (t + 1) ^ 2) - z ^ 3 / (8 * (t + 1) ^ 3)) * heatKernelW z t) z := by
  have hne : t + 1 ≠ 0 := by linarith
  rw [show (fun ξ ↦ partialSpace2 heatKernelW ξ t) =
      fun ξ ↦ (ξ ^ 2 / (4 * (t + 1) ^ 2) - 1 / (2 * (t + 1))) * heatKernelW ξ t from
    funext fun _ ↦ heatKernelW_partialSpace2 ht]
  have h1 : HasDerivAt (fun ξ ↦ ξ ^ 2 / (4 * (t + 1) ^ 2) - 1 / (2 * (t + 1)))
      (2 * z / (4 * (t + 1) ^ 2)) z := by
    simpa using ((hasDerivAt_pow 2 z).div_const (4 * (t + 1) ^ 2)).sub_const (1 / (2 * (t + 1)))
  refine (h1.mul (hasDerivAt_heatKernelW_space ht)).congr_deriv ?_
  field_simp [hne]; ring

private theorem heatKernelW_partialSpace3 {z t : ℝ} (ht : -1 < t) :
    partialSpace3 heatKernelW z t =
      (3 * z / (4 * (t + 1) ^ 2) - z ^ 3 / (8 * (t + 1) ^ 3)) * heatKernelW z t := by
  rw [partialSpace3_apply,
    show deriv (deriv (fun ξ ↦ heatKernelW ξ t)) = fun ξ ↦ partialSpace2 heatKernelW ξ t from
      funext fun ξ ↦ (partialSpace2_apply heatKernelW ξ t).symm]
  exact (hasDerivAt_heatKernelW_space3 ht).deriv

private theorem hasDerivAt_heatKernelW_time {z t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun τ ↦ heatKernelW z τ)
      ((z ^ 2 / (4 * (t + 1) ^ 2) - 1 / (2 * (t + 1))) * heatKernelW z t) t := by
  have hpos : 0 < t + 1 := by linarith
  have hne : t + 1 ≠ 0 := hpos.ne'
  have h4ne : 4 * (t + 1) ≠ 0 := by linarith
  have hrpow : HasDerivAt (fun τ ↦ (τ + 1) ^ (-(1 / 2 : ℝ)))
      (-(1 / (2 * (t + 1))) * (t + 1) ^ (-(1 / 2 : ℝ))) t := by
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl hne) (p := -(1 / 2 : ℝ))).comp t
      ((hasDerivAt_id' t).add_const 1)
    have hpow_eq : (t + 1) ^ (-(1 / 2 : ℝ) - 1) = (t + 1) ^ (-(1 / 2 : ℝ)) / (t + 1) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    refine h1.congr_deriv ?_
    rw [hpow_eq]; field_simp [hne]
  have harg : HasDerivAt (fun τ ↦ -z ^ 2 / (4 * (τ + 1))) (z ^ 2 / (4 * (t + 1) ^ 2)) t := by
    have hden : HasDerivAt (fun τ ↦ 4 * (τ + 1)) 4 t := by
      simpa using ((hasDerivAt_id' t).add_const 1).const_mul 4
    refine ((hasDerivAt_const t (-z ^ 2)).div hden h4ne).congr_deriv ?_
    field_simp [hne]; ring
  have hfn : (fun τ ↦ heatKernelW z τ) =
      (fun τ ↦ (τ + 1) ^ (-(1 / 2 : ℝ))) * fun τ ↦ Real.exp (-z ^ 2 / (4 * (τ + 1))) := rfl
  rw [hfn]
  refine (hrpow.mul harg.exp).congr_deriv ?_
  dsimp only [heatKernelW]; ring

private theorem heatKernelW_partialTime {z t : ℝ} (ht : -1 < t) :
    partialTime heatKernelW z t =
      (z ^ 2 / (4 * (t + 1) ^ 2) - 1 / (2 * (t + 1))) * heatKernelW z t := by
  rw [partialTime_apply]; exact (hasDerivAt_heatKernelW_time ht).deriv

private theorem heatKernelW_continuousOn :
    ContinuousOn (Function.uncurry heatKernelW) {q : ℝ × ℝ | -1 < q.2} :=
  fun _ hq ↦ (heatKernelW_contDiffAt2 (mem_ofPred_eq.mp hq)).continuousAt.continuousWithinAt

private theorem continuousOn_heatKernelW_mul {f c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c {q : ℝ × ℝ | -1 < q.2})
    (hf : ∀ q : ℝ × ℝ, -1 < q.2 → f q = c q * heatKernelW q.1 q.2) :
    ContinuousOn f {q : ℝ × ℝ | -1 < q.2} :=
  (hc.mul heatKernelW_continuousOn).congr fun q hq ↦ by
    dsimp only [Pi.mul_apply]; exact hf q (mem_ofPred_eq.mp hq)

private theorem heatKernelW_partialSpace_continuousOn :
    ContinuousOn (Function.uncurry (partialSpace heatKernelW)) {q : ℝ × ℝ | -1 < q.2} := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ -p.1 / (2 * (p.2 + 1))) {q : ℝ × ℝ | -1 < q.2} :=
    continuousOn_fst.neg.div (continuousOn_const.mul (continuousOn_snd.add continuousOn_const))
      fun q hq ↦ by linarith [mem_ofPred_eq.mp hq]
  exact continuousOn_heatKernelW_mul hc fun q hq ↦ heatKernelW_partialSpace hq

private theorem heatKernelW_partialSpace2_continuousOn :
    ContinuousOn (Function.uncurry (partialSpace2 heatKernelW)) {q : ℝ × ℝ | -1 < q.2} := by
  have hd2 : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * (p.2 + 1)) {q : ℝ × ℝ | -1 < q.2} :=
    continuousOn_const.mul (continuousOn_snd.add continuousOn_const)
  have hd4 : ContinuousOn (fun p : ℝ × ℝ ↦ 4 * (p.2 + 1) ^ 2) {q : ℝ × ℝ | -1 < q.2} :=
    continuousOn_const.mul ((continuousOn_snd.add continuousOn_const).pow 2)
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 / (4 * (p.2 + 1) ^ 2) - 1 / (2 * (p.2 + 1)))
      {q : ℝ × ℝ | -1 < q.2} :=
    ((continuousOn_fst.pow 2).div hd4 fun q hq ↦ by
      have : 0 < q.2 + 1 := by linarith [mem_ofPred_eq.mp hq]
      positivity).sub (continuousOn_const.div hd2 fun q hq ↦ by linarith [mem_ofPred_eq.mp hq])
  exact continuousOn_heatKernelW_mul hc fun q hq ↦ heatKernelW_partialSpace2 hq

private theorem heatKernelW_partialSpace3_continuousOn :
    ContinuousOn (Function.uncurry (partialSpace3 heatKernelW)) {q : ℝ × ℝ | -1 < q.2} := by
  have hd4 : ContinuousOn (fun p : ℝ × ℝ ↦ 4 * (p.2 + 1) ^ 2) {q : ℝ × ℝ | -1 < q.2} :=
    continuousOn_const.mul ((continuousOn_snd.add continuousOn_const).pow 2)
  have hd8 : ContinuousOn (fun p : ℝ × ℝ ↦ 8 * (p.2 + 1) ^ 3) {q : ℝ × ℝ | -1 < q.2} :=
    continuousOn_const.mul ((continuousOn_snd.add continuousOn_const).pow 3)
  have hc : ContinuousOn
      (fun p : ℝ × ℝ ↦ 3 * p.1 / (4 * (p.2 + 1) ^ 2) - p.1 ^ 3 / (8 * (p.2 + 1) ^ 3))
      {q : ℝ × ℝ | -1 < q.2} :=
    ((continuousOn_const.mul continuousOn_fst).div hd4 fun q hq ↦ by
      have : 0 < q.2 + 1 := by linarith [mem_ofPred_eq.mp hq]
      positivity).sub ((continuousOn_fst.pow 3).div hd8 fun q hq ↦ by
      have : 0 < q.2 + 1 := by linarith [mem_ofPred_eq.mp hq]
      positivity)
  exact continuousOn_heatKernelW_mul hc fun q hq ↦ heatKernelW_partialSpace3 hq

private theorem heatKernelW_partialTime_continuousOn :
    ContinuousOn (Function.uncurry (partialTime heatKernelW)) {q : ℝ × ℝ | -1 < q.2} :=
  heatKernelW_partialSpace2_continuousOn.congr fun q hq ↦ by
    have hq' : -1 < q.2 := mem_ofPred_eq.mp hq
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      heatKernelW_partialTime hq', heatKernelW_partialSpace2 hq']

/-- Non-constant heat-kernel solution of `(P_1)`: for
`w(z, t) = (t + 1)^(-1/2) * exp(-z^2 / (4 * (t + 1)))`, `s(t) = t`,
`L(t) = (t / (2 * (t + 1))) * w(t, t)`, `v(t) = (t + 1)^(-1/2)`, and `w_m(t) = w(t, t)`,
`(L, v, w_m)` is admissible with `w_m(0) > 0` and `(w, s)` solves `(P_1)`. -/
theorem isProblemP1Solution_heatKernel_model :
    let w : ℝ → ℝ → ℝ := fun z t ↦
      (t + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * (t + 1)))
    let s : ℝ → ℝ := fun t ↦ t
    let L : ℝ → ℝ := fun t ↦ t / (2 * (t + 1)) * w t t
    let v : ℝ → ℝ := fun t ↦ (t + 1) ^ (-(1 / 2 : ℝ))
    let w_m : ℝ → ℝ := fun t ↦ w t t
    IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧ IsProblemP1Solution L v w_m w s := by
  dsimp only
  change IsAdmissibleStefanCoeffs (fun t ↦ t / (2 * (t + 1)) * heatKernelW t t)
      (fun t ↦ (t + 1) ^ (-(1 / 2 : ℝ))) (fun t ↦ heatKernelW t t) ∧
    0 < heatKernelW 0 0 ∧
    IsProblemP1Solution (fun t ↦ t / (2 * (t + 1)) * heatKernelW t t)
      (fun t ↦ (t + 1) ^ (-(1 / 2 : ℝ))) (fun t ↦ heatKernelW t t) heatKernelW (fun t ↦ t)
  have h_wm_diff : ∀ t, -1 < t → DifferentiableAt ℝ (fun τ ↦ heatKernelW τ τ) t := fun t ht ↦
    ((heatKernelW_contDiffAt2 (p := (t, t)) ht).differentiableAt (by simp)).comp
      (f := fun τ : ℝ ↦ (τ, τ)) t (differentiableAt_id.prodMk differentiableAt_id)
  have hAdm : IsAdmissibleStefanCoeffs (fun t ↦ t / (2 * (t + 1)) * heatKernelW t t)
      (fun t ↦ (t + 1) ^ (-(1 / 2 : ℝ))) (fun t ↦ heatKernelW t t) := by
    rw [isAdmissibleStefanCoeffs_iff]
    refine ⟨?_, ?_, fun t ht ↦ mul_pos (div_pos ht (by linarith)) (heatKernelW_pos (by linarith)),
      fun t ht ↦ h_wm_diff t (by linarith), fun t ht ↦ ⟨heatKernelW_pos (by linarith), ?_⟩,
      by dsimp only [heatKernelW]; simp⟩
    · have hwm_cont : ContinuousOn (fun t ↦ heatKernelW t t) (Ioi 0) :=
        fun t ht ↦ (h_wm_diff t (by linarith [mem_Ioi.mp ht])).continuousAt.continuousWithinAt
      have hd : ContinuousOn (fun t : ℝ ↦ 2 * (t + 1)) (Ioi 0) :=
        continuousOn_const.mul (continuousOn_id.add continuousOn_const)
      exact (continuousOn_id.div hd fun t ht ↦ by linarith [mem_Ioi.mp ht]).mul hwm_cont
    · intro t ht
      exact (ContDiffAt.comp (n := (1 : ℕ)) (g := fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) t
        (Real.contDiffAt_rpow_const_of_ne (by linarith [mem_Ioi.mp ht] : t + 1 ≠ 0))
        (contDiffAt_id.add contDiffAt_const)).continuousAt.continuousWithinAt
    · dsimp only [heatKernelW]
      have hexp_lt : Real.exp (-t ^ 2 / (4 * (t + 1))) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ht))
          (by linarith))
      have hrpow_pos : 0 < (t + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
      nlinarith
  have hw_reg : IsClassicalHeatRegOn heatKernelW (movingDomain (fun t ↦ t)) := by
    have hsub : movingDomain (fun t ↦ t) ⊆ {q : ℝ × ℝ | -1 < q.2} := fun q hq ↦
      mem_ofPred_eq.mpr (by linarith [(mem_movingDomain_iff.mp hq).1])
    refine isClassicalHeatRegOn_iff.mpr ⟨heatKernelW_continuousOn.mono hsub,
      heatKernelW_partialSpace_continuousOn.mono hsub,
      heatKernelW_partialTime_continuousOn.mono hsub,
      heatKernelW_partialSpace2_continuousOn.mono hsub, fun p hp ↦ ?_⟩
    have hp1 : -1 < p.2 := mem_ofPred_eq.mp (hsub hp)
    exact ⟨(hasDerivAt_heatKernelW_space hp1).differentiableAt,
      (hasDerivAt_heatKernelW_time hp1).differentiableAt,
      (hasDerivAt_heatKernelW_space2 hp1).differentiableAt⟩
  refine ⟨hAdm, heatKernelW_pos (by norm_num), ?_⟩
  rw [isProblemP1Solution_iff]
  refine ⟨fun _ ht ↦ ht, fun _ _ ↦ differentiableAt_id, hw_reg,
    fun z t ht _ _ ↦ by
      rw [heatKernelW_partialSpace2 (by linarith), heatKernelW_partialTime (by linarith)],
    fun t ht ↦ ⟨(hasDerivAt_heatKernelW_space (by linarith)).differentiableAt, by
      rw [heatKernelW_partialSpace (by linarith), deriv_id'']; ring⟩,
    fun _ _ ↦ rfl, fun t _ ↦ by dsimp only [heatKernelW]; simp, rfl⟩

private theorem heatKernel_coleHopf_isProblemP2 {σ : ℝ} (hσ : 0 < σ) :
    IsProblemP2Solution σ (fun t ↦ t / (2 * (t + 1)) * heatKernelW t t)
      (fun t ↦ (t + 1) ^ (-(1 / 2 : ℝ))) (fun t ↦ heatKernelW t t)
      (coleHopfTransform σ heatKernelW) (fun t ↦ t) := by
  obtain ⟨hAdm, _, hP1⟩ := isProblemP1Solution_heatKernel_model
  have hopen_t : IsOpen {q : ℝ × ℝ | -1 < q.2} := isOpen_lt continuous_const continuous_snd
  exact theorem_2_2_theo_1_2 hσ hAdm hP1 continuous_id.continuousWithinAt
    (fun _ _ ↦ heatKernelW_continuousOn.mono fun q hq ↦ mem_ofPred_eq.mpr (by
      rcases hq with hqD | hqB
      · linarith [(mem_boundedMovingDomain_iff.mp hqD).1]
      · linarith [(mem_parabolicBoundary_iff.mp hqB).1]))
    (fun p hp ↦ heatKernelW_contDiffAt2 (by linarith [(mem_movingDomain_iff.mp hp).1]))
    (fun p hp ↦ (hasDerivAt_heatKernelW_space3
      (by linarith [(mem_movingDomain_iff.mp hp).1])).differentiableAt)
    (heatKernelW_partialSpace3_continuousOn.mono fun q hq ↦
      mem_ofPred_eq.mpr (by linarith [(mem_movingDomain_iff.mp hq).1]))
    (heatKernelW_partialSpace_continuousOn.mono fun q hq ↦
      mem_ofPred_eq.mpr (by linarith [(mem_closedMovingSlice_iff.mp hq).1]))
    (fun t ht ↦ (heatKernelW_contDiffAt2 (by linarith)).differentiableAt (by simp))
    (fun t ht ↦ (hasDerivAt_heatKernelW_space2 (by linarith)).differentiableAt)
    (fun t ht ↦ (heatKernelW_partialSpace2_continuousOn.continuousAt
      (hopen_t.mem_nhds (mem_ofPred_eq.mpr (by linarith)))).continuousWithinAt)
    (fun t ht ↦ (heatKernelW_partialTime_continuousOn.continuousAt
      (hopen_t.mem_nhds (mem_ofPred_eq.mpr (by linarith)))).continuousWithinAt)

private theorem heatKernel_coleHopf_eq {σ : ℝ} (hσ : 0 < σ) {z t : ℝ} (ht : -1 < t) :
    coleHopfTransform σ heatKernelW z t = z / (σ * (t + 1)) := by
  have hw_ne := (heatKernelW_pos (z := z) ht).ne'
  have h1_ne : t + 1 ≠ 0 := by linarith
  rw [coleHopfTransform_apply, heatKernelW_partialSpace ht]
  field_simp [hw_ne, hσ.ne', h1_ne]

/-- Non-vacuity of `theorem_2_2_theo_1_2` with strictly positive spatial Burgers slope `x_z > 0`:
for the heat-kernel solution `w(z, t) = (t + 1)^(-1/2) * exp(-z^2 / (4 * (t + 1)))` with
`s(t) = t`, `theorem_2_2_theo_1_2` yields a solution `(x, s)` of `(P_2)` satisfying
`x_z(z, t) = 1 / (σ * (t + 1)) > 0` for all `t > -1`. -/
theorem exists_problemP1_and_problemP2_heatKernel {σ : ℝ} (hσ : 0 < σ) :
    ∃ (L v w_m : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧
      0 < w_m 0 ∧
      (∀ t, 0 < t → 0 < s t) ∧
      IsProblemP1Solution L v w_m w s ∧
      IsProblemP2Solution σ L v w_m (coleHopfTransform σ w) s ∧
      ∀ z t, -1 < t →
        partialSpace (coleHopfTransform σ w) z t = 1 / (σ * (t + 1)) ∧
          0 < partialSpace (coleHopfTransform σ w) z t := by
  obtain ⟨hAdm, hwm0_pos, hP1⟩ := isProblemP1Solution_heatKernel_model
  let s : ℝ → ℝ := fun t ↦ t
  let L : ℝ → ℝ := fun t ↦ t / (2 * (t + 1)) * heatKernelW t t
  let v : ℝ → ℝ := fun t ↦ (t + 1) ^ (-(1 / 2 : ℝ))
  let w_m : ℝ → ℝ := fun t ↦ heatKernelW t t
  refine ⟨L, v, w_m, heatKernelW, s, hAdm, hwm0_pos, fun _ ht ↦ ht, hP1,
    heatKernel_coleHopf_isProblemP2 hσ, fun z t ht ↦ ?_⟩
  have hd : HasDerivAt (fun ξ ↦ coleHopfTransform σ heatKernelW ξ t) (1 / (σ * (t + 1))) z := by
    rw [show (fun ξ ↦ coleHopfTransform σ heatKernelW ξ t) = fun ξ ↦ ξ / (σ * (t + 1)) from
      funext fun ξ ↦ heatKernel_coleHopf_eq hσ ht]
    simpa using (hasDerivAt_id z).div_const (σ * (t + 1))
  have heq : partialSpace (coleHopfTransform σ heatKernelW) z t = 1 / (σ * (t + 1)) := by
    rw [partialSpace_apply, hd.deriv]
  exact ⟨heq, by rw [heq]; exact div_pos one_pos (mul_pos hσ (by linarith))⟩

/-- Non-constant non-vacuity witness for `theorem_2_3_inverse_coleHopf`: for the heat-kernel
Burgers field `x(z, t) = z / (σ * (t + 1))` with `s(t) = t` and admissible coefficients
`L(t) = (t / (2 * (t + 1))) * w(t, t)`, `v(t) = (t + 1)^(-1/2)`, `w_m(t) = w(t, t)`, all
hypotheses of Theorem 2.3 hold, `x_z(z, t) > 0` for `t > 0` and `0 ≤ z ≤ s(t)`, and
`inverseColeHopfTransform σ w_m x s` solves `(P_1)`. -/
theorem exists_problemP2_to_problemP1_heatKernel {σ : ℝ} (hσ : 0 < σ) :
    ∃ (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧
      0 < w_m 0 ∧
      IsProblemP2Solution σ L v w_m x s ∧
      ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s) ∧
      (∀ t, 0 < t → ∃ U : Set (ℝ × ℝ),
        IsOpen U ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ U ∧
        ContinuousOn (Function.uncurry x) U ∧
        ContinuousOn (Function.uncurry (partialTime x)) U ∧
        ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2) ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s t → 0 < partialSpace x z t) ∧
      IsProblemP1Solution L v w_m (inverseColeHopfTransform σ w_m x s) s := by
  obtain ⟨hAdm, hwm0_pos, _⟩ := isProblemP1Solution_heatKernel_model
  let s : ℝ → ℝ := fun t ↦ t
  let L : ℝ → ℝ := fun t ↦ t / (2 * (t + 1)) * heatKernelW t t
  let v : ℝ → ℝ := fun t ↦ (t + 1) ^ (-(1 / 2 : ℝ))
  let w_m : ℝ → ℝ := fun t ↦ heatKernelW t t
  let x : ℝ → ℝ → ℝ := fun z t ↦ z / (σ * (t + 1))
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | -1 < q.2}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hx_deriv_space (z t : ℝ) : HasDerivAt (fun ξ ↦ x ξ t) (1 / (σ * (t + 1))) z := by
    simpa using (hasDerivAt_id z).div_const (σ * (t + 1))
  have hx_space (z t : ℝ) : partialSpace x z t = 1 / (σ * (t + 1)) := by
    rw [partialSpace_apply, (hx_deriv_space z t).deriv]
  have hx_space2 (z t : ℝ) : partialSpace2 x z t = 0 := by
    rw [partialSpace2_apply, show deriv (fun ξ ↦ x ξ t) = fun _ ↦ 1 / (σ * (t + 1)) from
      funext fun ξ ↦ (hx_deriv_space ξ t).deriv, deriv_const]
  have hx_deriv_time {z t : ℝ} (ht : -1 < t) :
      HasDerivAt (fun τ ↦ x z τ) (-z / (σ * (t + 1) ^ 2)) t := by
    have hden : HasDerivAt (fun τ ↦ σ * (τ + 1)) σ t := by
      simpa using ((hasDerivAt_id t).add_const 1).const_mul σ
    have hne : σ * (t + 1) ≠ 0 := (mul_pos hσ (by linarith)).ne'
    refine ((hasDerivAt_const t z).div hden hne).congr_deriv ?_
    have h1 : t + 1 ≠ 0 := by linarith
    field_simp [hσ.ne', h1]; ring
  have hx_time {z t : ℝ} (ht : -1 < t) : partialTime x z t = -z / (σ * (t + 1) ^ 2) := by
    rw [partialTime_apply, (hx_deriv_time ht).deriv]
  have hden1 : ContinuousOn (fun q : ℝ × ℝ ↦ σ * (q.2 + 1)) U :=
    continuousOn_const.mul (continuousOn_snd.add continuousOn_const)
  have hden2 : ContinuousOn (fun q : ℝ × ℝ ↦ σ * (q.2 + 1) ^ 2) U :=
    continuousOn_const.mul ((continuousOn_snd.add continuousOn_const).pow 2)
  have hx_cont_U : ContinuousOn (Function.uncurry x) U :=
    continuousOn_fst.div hden1 fun q hq ↦ (mul_pos hσ (by linarith [mem_ofPred_eq.mp hq])).ne'
  have hxz_cont_U : ContinuousOn (Function.uncurry (partialSpace x)) U :=
    ((continuousOn_const (c := (1 : ℝ))).div hden1 fun q hq ↦
      (mul_pos hσ (by linarith [mem_ofPred_eq.mp hq])).ne').congr fun q _ ↦ by
        rw [Function.uncurry_apply_pair, hx_space]; rfl
  have hxt_cont_U : ContinuousOn (Function.uncurry (partialTime x)) U :=
    (continuousOn_fst.neg.div hden2 fun q hq ↦ by
      have hq1 : 0 < q.2 + 1 := by linarith [mem_ofPred_eq.mp hq]
      positivity).congr fun q hq ↦ by
        rw [Function.uncurry_apply_pair, hx_time (mem_ofPred_eq.mp hq)]; rfl
  have hxzz_cont_U : ContinuousOn (Function.uncurry (partialSpace2 x)) U := by
    rw [show Function.uncurry (partialSpace2 x) = fun _ : ℝ × ℝ ↦ (0 : ℝ) from
      funext fun ⟨z, t⟩ ↦ hx_space2 z t]
    exact continuousOn_const
  have hD_sub : movingDomain s ⊆ U := fun q hq ↦
    mem_ofPred_eq.mpr (by linarith [(mem_movingDomain_iff.mp hq).1])
  have hx_reg : IsClassicalHeatRegOn x (movingDomain s) :=
    isClassicalHeatRegOn_iff.mpr ⟨hx_cont_U.mono hD_sub, hxz_cont_U.mono hD_sub,
      hxt_cont_U.mono hD_sub, hxzz_cont_U.mono hD_sub, fun p hp ↦
        ⟨(hx_deriv_space p.1 p.2).differentiableAt,
          (hx_deriv_time (mem_ofPred_eq.mp (hD_sub hp))).differentiableAt, by
            rw [show (fun ξ ↦ partialSpace x ξ p.2) = fun _ ↦ 1 / (σ * (p.2 + 1)) from
              funext (hx_space · p.2)]
            exact differentiableAt_const _⟩⟩
  rcases isProblemP2Solution_iff.mp (heatKernel_coleHopf_isProblemP2 hσ) with
    ⟨hs_pos, hs_diff, _, _, h3b_ch, h3c_ch, h3d_ch, hs0⟩
  have hP2 : IsProblemP2Solution σ L v w_m x s := by
    rw [isProblemP2Solution_iff]
    refine ⟨hs_pos, hs_diff, hx_reg, fun z t ht _ _ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_, hs0⟩
    · rw [hx_time (by linarith), hx_space2, hx_space]
      dsimp only [x]; field_simp [hσ.ne', show t + 1 ≠ 0 by linarith]; ring
    · have hch : x (s t) t = coleHopfTransform σ heatKernelW (s t) t :=
        (heatKernel_coleHopf_eq hσ (z := s t) (t := t) (by linarith)).symm
      rw [hch]; exact h3b_ch t ht
    · have hps : partialSpace (coleHopfTransform σ heatKernelW) (s t) t = partialSpace x (s t) t :=
        partialSpace_congr_space fun ξ ↦
          heatKernel_coleHopf_eq hσ (z := ξ) (t := t) (by linarith)
      have hch : x (s t) t = coleHopfTransform σ heatKernelW (s t) t :=
        (heatKernel_coleHopf_eq hσ (z := s t) (t := t) (by linarith)).symm
      refine ⟨(hx_deriv_space (s t) t).differentiableAt, ?_⟩
      rw [← hps, hch]
      exact (h3c_ch t ht).2
    · rw [show (fun ξ ↦ x ξ t) = fun ξ ↦ coleHopfTransform σ heatKernelW ξ t from
        funext fun ξ ↦ (heatKernel_coleHopf_eq hσ (z := ξ) (t := t) (by linarith)).symm]
      exact h3d_ch t ht
  have hxz_cont_slice : ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s) :=
    hxz_cont_U.mono fun q hq ↦ mem_ofPred_eq.mpr (by linarith [(mem_closedMovingSlice_iff.mp hq).1])
  have hx_open : ∀ t, 0 < t → ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ V ∧
      ContinuousOn (Function.uncurry x) V ∧ ContinuousOn (Function.uncurry (partialTime x)) V ∧
      ∀ q ∈ V, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2 := fun t ht ↦
    ⟨U, hU_open, fun q hq ↦ mem_ofPred_eq.mpr (by linarith [mem_singleton_iff.mp hq.2]),
      hx_cont_U, hxt_cont_U, fun q hq ↦ (hx_deriv_time (mem_ofPred_eq.mp hq)).differentiableAt⟩
  exact ⟨L, v, w_m, x, s, hAdm, hwm0_pos, hP2, hxz_cont_slice, hx_open,
    fun z t ht _ _ ↦ by rw [hx_space]; exact div_pos one_pos (mul_pos hσ (by linarith)),
    theorem_2_3_inverse_coleHopf hσ hAdm hP2 hxz_cont_slice hx_open⟩

end Papers.arxiv_2501_08746

end
