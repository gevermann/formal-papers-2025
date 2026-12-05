module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.WaveJumpSystem

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Printed Lower-Order Terms in the Nonlinear Wave Equations

This module constructs smooth, strictly positive-density compressible MHD current-vortex-sheet
solutions satisfying all standing physical and regularity assumptions ($\gamma > 1$, $\rho^\pm > 0$,
$|f| < 1$, admissible cutoff $\chi$, classical and flattened bulk MHD equations, and
Rankine–Hugoniot tangential-discontinuity boundary conditions) that witness the discrepancies in
the printed formulas for $\mathcal{F}$ in `(1.29)` and $\mathcal{G}$ in `(1.30)` from
Subsection 1.3 of Binqiang Xie, Yueyang Feng, and Ying Zhang, *"The stability of current vortex
sheets with transverse magnetic field"*, `arXiv:2504.18303v1`, under standard Lean axioms.

## Main declarations

- `exists_smooth_mhd_counterexample_printed_waveForceF`: smooth strictly positive-density
  compressible MHD solution where `printedWaveForceF` differs from the left-hand side of `(1.29)`
  due to the omitted magnetic-Jacobian commutator term
  $-\sum_{k,i} (e^{-h}\breve{B}\cdot\nabla A_{ki})\partial_k B_i$.
- `exists_smooth_mhd_counterexample_printed_waveForceG`: smooth strictly positive-density
  compressible MHD solution on $(-1/2, 1/2)$ where `printedWaveForceG` differs from the left-hand
  side of `(1.30)` due to reversed signs on
  $(\partial_t + \breve{v}\cdot\nabla)B(\nabla^\psi\cdot v)$ and the scalar-gradient couplings.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Subsection 1.3 (`(1.29)`): `exists_smooth_mhd_counterexample_printed_waveForceF`.
- Subsection 1.3 (`(1.30)`): `exists_smooth_mhd_counterexample_printed_waveForceG`.

## Formalization Notes

- In Subsection 1.3 (`(1.29)`), expanding $\nabla^\psi \cdot (e^{-h}(\breve{B}\cdot \nabla) B)$
  under $\nabla^\psi \cdot B = 0$ produces the magnetic-Jacobian commutator
  $-\sum_{k,i} (e^{-h}\breve{B}\cdot\nabla A_{ki})\partial_k B_i$, which is omitted in the printed
  expression for $\mathcal{F}$ and is nonzero on the smooth solution constructed in
  `exists_smooth_mhd_counterexample_printed_waveForceF`.
- In Subsection 1.3 (`(1.30)`), the printed expression for $\mathcal{G}$ reverses the signs on
  $(\partial_t + \breve{v}\cdot\nabla)B(\nabla^\psi\cdot v)$ and the scalar-gradient couplings,
  yielding a nonzero discrepancy on the smooth solution constructed in
  `exists_smooth_mhd_counterexample_printed_waveForceG`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_18303

open Filter Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_coord_sum' (u v : E3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma hasDerivAt_vec3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 s : ℝ}
    (h0 : HasDerivAt f0 d0 s) (h1 : HasDerivAt f1 d1 s) (h2 : HasDerivAt f2 d2 s) :
    HasDerivAt (fun r ↦ vec3 (f0 r) (f1 r) (f2 r)) (vec3 d0 d1 d2) s := by
  rw [show (fun r ↦ vec3 (f0 r) (f1 r) (f2 r)) = fun r ↦
      f0 r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      f1 r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      f2 r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext fun r ↦ by
    ext i; fin_cases i <;> simp [vec3_def]]
  refine (((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)).congr_deriv ?_
  ext i; fin_cases i <;> simp [vec3_def]

private lemma hasDerivAt_line {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {p v : E}
    (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun s : ℝ ↦ F (p + s • v)) (fderiv ℝ F p v) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hF0 : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  exact hF0.comp_hasDerivAt 0 hline

private lemma hasDerivAt_time_of_uncurry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : ℝ → E → F} {t : ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)) :
    HasDerivAt (fun s ↦ Φ s x) (fderiv ℝ (Function.uncurry Φ) (t, x) (1, 0)) t := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact HasFDerivAt.comp_hasDerivAt t hΦ.hasFDerivAt hp

private lemma hasFDerivAt_space_of_uncurry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : ℝ → E → F} {t : ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)) :
    HasFDerivAt (Φ t)
      ((fderiv ℝ (Function.uncurry Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
  hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

private lemma fderiv_coord3_apply {V : E3 → E3} {x w : E3} (hV : DifferentiableAt ℝ V x)
    (i : Fin 3) : fderiv ℝ (fun y ↦ V y i) x w = fderiv ℝ V x w i :=
  DFunLike.congr_fun
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hV.hasFDerivAt).fderiv w

private lemma spatialDiv_eq_sum_partialDeriv {V : E3 → E3} {x : E3}
    (hV : DifferentiableAt ℝ V x) :
    spatialDiv V x = ∑ k : Fin 3, partialDeriv k (fun y ↦ V y k) x := by
  rw [spatialDiv_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : DifferentiableAt ℝ (fun y ↦ V y k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hV
  rw [← fderiv_coord3_apply hV k, ← partialDeriv_eq_fderiv hk]

/-- Smooth, strictly positive-density compressible MHD current-vortex-sheet solution satisfying all
standing physical and regularity assumptions ($\gamma > 1$, $\rho^\pm > 0$, $|f| < 1$, admissible
cutoff $\chi$, classical/flattened bulk MHD equations, and Rankine–Hugoniot boundary conditions) on
which the printed formula `printedWaveForceF` differs from the true left-hand side of the
flattened log-density wave equation because of the omitted magnetic-Jacobian commutator term. -/
theorem exists_smooth_mhd_counterexample_printed_waveForceF :
    ∃ (γGas a : ℝ) (χ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ρPos ρNeg hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (uPos uNeg HPos HNeg vPos vNeg BPos BNeg :
        ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)),
      1 < γGas ∧ 0 ≤ a ∧ a ≤ 1 ∧ IsAdmissibleCutoff χ ∧
      ContDiff ℝ ∞ (Function.uncurry f) ∧ (∀ t x', |f t x'| < 1) ∧
      ContDiff ℝ ∞ (Function.uncurry ρPos) ∧ ContDiff ℝ ∞ (Function.uncurry ρNeg) ∧
      ContDiff ℝ ∞ (Function.uncurry uPos) ∧ ContDiff ℝ ∞ (Function.uncurry uNeg) ∧
      ContDiff ℝ ∞ (Function.uncurry HPos) ∧ ContDiff ℝ ∞ (Function.uncurry HNeg) ∧
      hPos = flatteningPullback χ a f (fun t z ↦ Real.log (ρPos t z)) ∧
      hNeg = flatteningPullback χ a f (fun t z ↦ Real.log (ρNeg t z)) ∧
      vPos = flatteningPullback χ a f uPos ∧ vNeg = flatteningPullback χ a f uNeg ∧
      BPos = flatteningPullback χ a f HPos ∧ BNeg = flatteningPullback χ a f HNeg ∧
      (∀ t z, 0 < ρPos t z ∧ 0 < ρNeg t z) ∧
      (∀ t, IsClassicalMHDSolutionOn (fun ρ ↦ ρ ^ γGas) {t}
        (movingUpperDomain f t) ρPos uPos HPos) ∧
      (∀ t, IsClassicalMHDSolutionOn (fun ρ ↦ ρ ^ γGas) {t}
        (movingLowerDomain f t) ρNeg uNeg HNeg) ∧
      (∀ t, SatisfiesKHBoundary (fun ρ ↦ ρ ^ γGas) f t ρPos ρNeg uPos uNeg HPos HNeg) ∧
      IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) univ upperHalfSpace hPos vPos BPos ∧
      IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) univ lowerHalfSpace hNeg vNeg BNeg ∧
      (∀ t, SatisfiesFlattenedKHBoundary γGas f t hPos hNeg vPos vNeg BPos BNeg) ∧
      x ∈ upperHalfSpace ∧ flatteningJacobian (frontExtension χ a f) 0 x ≠ 0 ∧
      flattenedConvectiveOp (frontExtension χ a f) vPos
          (fun s y ↦ flattenedConvectiveOp (frontExtension χ a f) vPos hPos s y) 0 x -
        logSoundSpeedSq γGas (hPos 0 x) *
          flattenedLaplacian (frontExtension χ a f) 0 (hPos 0) x -
        (Real.exp (hPos 0 x))⁻¹ *
          flattenedLaplacian (frontExtension χ a f) 0 (fun y ↦ ‖BPos 0 y‖ ^ 2 / 2) x ≠
        printedWaveForceF γGas (frontExtension χ a f) hPos vPos BPos 0 x := by
  obtain ⟨χ, hχ⟩ := exists_isAdmissibleCutoff
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  have hb_c : ContDiff ℝ ∞ b := b.contDiff
  have hb_diff : Differentiable ℝ b := hb_c.differentiable (by simp)
  have hb_sq_diff : ∀ z : ℝ, DifferentiableAt ℝ (fun w ↦ b w ^ 2) z :=
    fun z ↦ (hb_diff z).pow 2
  have hb2 : b 2 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hb3 : b 3 = 0 := b.zero_of_le_dist (by simp [b, Real.dist_eq]; norm_num)
  obtain ⟨zStar, hzStar_mem, hzStar_deriv⟩ :=
    exists_deriv_eq_slope (fun w ↦ b w ^ 2) (by norm_num : (2 : ℝ) < 3)
      (fun z _ ↦ (hb_sq_diff z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hb_sq_diff z).differentiableWithinAt)
  have hb_zStar_ne : b zStar ≠ 0 := by
    intro h0
    have hd : deriv (fun w ↦ b w ^ 2) zStar = 0 := by
      have hds := (hb_diff zStar).hasDerivAt.pow 2
      change HasDerivAt (fun w ↦ b w ^ 2) _ zStar at hds
      simpa [h0] using hds.deriv
    rw [hb2, hb3] at hzStar_deriv; norm_num at hzStar_deriv
    linarith
  have hdb_zStar_ne : deriv b zStar ≠ 0 := by
    intro h0
    have hd : deriv (fun w ↦ b w ^ 2) zStar = 0 := by
      have hds := (hb_diff zStar).hasDerivAt.pow 2
      change HasDerivAt (fun w ↦ b w ^ 2) _ zStar at hds
      simpa [h0] using hds.deriv
    rw [hb2, hb3] at hzStar_deriv; norm_num at hzStar_deriv
    linarith
  have hb_zero_of_le : ∀ w : ℝ, w ≤ 1 → b w = 0 := fun w hw ↦
    b.zero_of_le_dist (by
      rw [Real.dist_eq]; change 1 ≤ |w - 2|; exact le_abs.mpr (Or.inr (by linarith)))
  have hb_bounds : ∀ w : ℝ, 0 ≤ b w ∧ b w ≤ 1 := fun w ↦ ⟨b.nonneg, b.le_one⟩
  let f : ℝ → E2 → ℝ := fun _ x' ↦ (1 / 2 : ℝ) * Real.sin (x' 0)
  let ρ : ℝ → E3 → ℝ := fun _ z ↦ Real.sqrt (2 - (b (z 2) / 2) ^ 2 / 2)
  let u : ℝ → E3 → E3 := fun _ _ ↦ 0
  let H : ℝ → E3 → E3 := fun _ z ↦ vec3 (b (z 2) / 2) 0 0
  have hf_bound : ∀ t x', |f t x'| ≤ 1 / 2 := fun t x' ↦ by
    rw [show f t x' = (1 / 2 : ℝ) * Real.sin (x' 0) from rfl, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.abs_sin_le_one (x' 0)]
  have harg_ge : ∀ z : E3, 15 / 8 ≤ 2 - (b (z 2) / 2) ^ 2 / 2 := fun z ↦ by
    have ⟨h0, h1⟩ := hb_bounds (z 2)
    have hsq : (b (z 2) / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hρ_pos : ∀ t z, 0 < ρ t z := fun t z ↦
    Real.sqrt_pos.mpr (by linarith [harg_ge z])
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry f) :=
    contDiff_const.mul
      (Real.contDiff_sin.comp ((contDiff_piLp_apply 2 (i := 0)).comp contDiff_snd))
  have hH_smooth : ContDiff ℝ ∞ (Function.uncurry H) := by
    refine contDiff_piLp' 2 fun i ↦ ?_; fin_cases i
    · change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ b (p.2 2) / 2)
      exact (hb_c.comp ((contDiff_piLp_apply 2 (i := 2)).comp contDiff_snd)).div_const 2
    · change ContDiff ℝ ∞ (fun _ : ℝ × E3 ↦ (0 : ℝ)); exact contDiff_const
    · change ContDiff ℝ ∞ (fun _ : ℝ × E3 ↦ (0 : ℝ)); exact contDiff_const
  have hρ_smooth : ContDiff ℝ ∞ (Function.uncurry ρ) := by
    refine ContDiff.sqrt ?_ (fun p ↦ by linarith [harg_ge p.2])
    change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ 2 - (b (p.2 2) / 2) ^ 2 / 2)
    exact contDiff_const.sub (((hb_c.comp ((contDiff_piLp_apply 2 (i := 2)).comp
      contDiff_snd)).div_const 2).pow 2 |>.div_const 2)
  have hH_space_diff : ∀ s z, DifferentiableAt ℝ (H s) z := fun s z ↦
    (hasFDerivAt_space_of_uncurry (hH_smooth.differentiable (by simp) (s, z))).differentiableAt
  have hclass : ∀ (t : ℝ) (U : Set E3),
      IsClassicalMHDSolutionOn (fun r : ℝ ↦ r ^ (2 : ℝ)) {t} U ρ u H := by
    intro t U; rw [isClassicalMHDSolutionOn_def]; intro s _ z _
    have htot : ∀ y : E3, totalPressure (ρ s y ^ (2 : ℝ)) (H s y) = 2 := fun y ↦ by
      rw [totalPressure_def, Real.rpow_two (ρ s y), Real.sq_sqrt (by linarith [harg_ge y])]
      have hnorm : ‖H s y‖ ^ 2 = (b (y 2) / 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp only [H, vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
        ring
      rw [hnorm]; ring
    refine ⟨hρ_pos s z, ?_, ?_, ?_, ?_⟩
    · have hzero : (fun y : E3 ↦ ρ s y • u s y) = fun _ ↦ 0 := funext fun _ ↦ by simp [u]
      rw [show (fun r ↦ ρ r z) = fun _ ↦ ρ s z from rfl, deriv_const, hzero]
      simp
    · have hru_t : (fun r ↦ ρ r z • u r z) = fun _ ↦ 0 := funext fun _ ↦ by simp [u]
      have hru_x : (fun y : E3 ↦ ρ s y • u s y) = fun _ ↦ 0 := funext fun _ ↦ by simp [u]
      have htdiv0 : tensorFluxDiv (fun _ : E3 ↦ 0) (u s) z = 0 := by
        ext j; simp [tensorFluxDiv_def]
      have htdivH : tensorFluxDiv (H s) (H s) z = 0 := by
        ext j
        have hVj : DifferentiableAt ℝ (fun y ↦ H s y j • H s y) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp z
            (hH_space_diff s z)).smul (hH_space_diff s z)
        rw [tensorFluxDiv_apply, spatialDiv_eq_sum_partialDeriv hVj, Fin.sum_univ_three,
          PiLp.zero_apply]
        have hp0 : partialDeriv 0 (fun y ↦ (H s y j • H s y) 0) z = 0 := by
          rw [partialDeriv_def]
          have h0 : (fun r : ℝ ↦ (H s (z + r • EuclideanSpace.single 0 1) j •
              H s (z + r • EuclideanSpace.single 0 1)) 0) =
              fun _ ↦ (H s z j • H s z) 0 := funext fun r ↦ by simp [H]
          rw [h0, deriv_const]
        have hp1 : partialDeriv 1 (fun y ↦ (H s y j • H s y) 1) z = 0 := by
          rw [partialDeriv_def]; simp [H]
        have hp2 : partialDeriv 2 (fun y ↦ (H s y j • H s y) 2) z = 0 := by
          rw [partialDeriv_def]; simp [H]
        rw [hp0, hp1, hp2]; ring
      have hgrad : spatialGrad (fun y ↦ totalPressure (ρ s y ^ (2 : ℝ)) (H s y)) z = 0 := by
        rw [funext htot]; ext j; simp [spatialGrad_def]
      rw [hru_t, deriv_const, hru_x, htdiv0, htdivH, hgrad]; simp
    · have hcross : (fun y ↦ crossProd (u s y) (H s y)) = fun _ ↦ 0 := funext fun y ↦ by
        ext j; fin_cases j <;> simp [u, crossProd_def]
      have hcurl : spatialCurl (fun _ : E3 ↦ (0 : E3)) z = 0 := by
        ext j; fin_cases j <;> simp [spatialCurl_def]
      rw [show (fun r ↦ H r z) = fun _ ↦ H s z from rfl, deriv_const, hcross, hcurl, sub_self]
    · rw [spatialDiv_eq_sum_partialDeriv (hH_space_diff s z), Fin.sum_univ_three]
      have hp0 : partialDeriv 0 (fun y ↦ H s y 0) z = 0 := by
        rw [partialDeriv_def]
        have h0 : (fun r : ℝ ↦ H s (z + r • EuclideanSpace.single 0 1) 0) =
            fun _ ↦ b (z 2) / 2 := funext fun r ↦ by simp [H]
        rw [h0, deriv_const]
      have hp1 : partialDeriv 1 (fun y ↦ H s y 1) z = 0 := by rw [partialDeriv_def]; simp [H]
      have hp2 : partialDeriv 2 (fun y ↦ H s y 2) z = 0 := by rw [partialDeriv_def]; simp [H]
      rw [hp0, hp1, hp2]; ring
  have hKH : ∀ t, SatisfiesKHBoundary (fun r : ℝ ↦ r ^ (2 : ℝ)) f t ρ ρ u u H H := by
    intro t; rw [satisfiesKHBoundary_def]; intro y hy
    rw [mem_movingInterface] at hy
    have hz2 : |y 2| ≤ 1 / 2 := by rw [hy]; exact hf_bound t (tangentialProj y)
    have hb0 : b (y 2) = 0 := hb_zero_of_le (y 2) (by linarith [(abs_le.mp hz2).2])
    have hHy : H t y = 0 := by ext i; fin_cases i <;> simp [H, hb0]
    have hdtf : deriv (fun s ↦ f s (tangentialProj y)) t = 0 := by simp [f]
    simp [u, hHy, hdtf]
  let a : ℝ := 1 / 2
  let ψ := frontExtension χ a f
  let σ : ℝ → E3 → ℝ := fun s z ↦ Real.log (ρ s z)
  let hPos := flatteningPullback χ a f σ
  let vPos := flatteningPullback χ a f u
  let BPos := flatteningPullback χ a f H
  have hexp_σ : (fun s z ↦ Real.exp (σ s z)) = ρ :=
    funext fun s ↦ funext fun z ↦ Real.exp_log (hρ_pos s z)
  have hσ_smooth : ContDiff ℝ ∞ (Function.uncurry σ) := by
    change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ Real.log (Function.uncurry ρ p))
    exact hρ_smooth.log fun p ↦ (hρ_pos p.1 p.2).ne'
  have hσ_diff := hσ_smooth.differentiable (by simp)
  have hu_diff : Differentiable ℝ (Function.uncurry u) := differentiable_const 0
  have hH_diff := hH_smooth.differentiable (by simp)
  have hlog : ∀ (t : ℝ) (U : Set E3), IsLogDensityMHDSolutionOn 2 {t} U σ u H := fun t U ↦ by
    refine (isClassicalMHDSolutionOn_iff_logDensity
      (fun s _ z _ ↦ (hasDerivAt_time_of_uncurry (hσ_diff (s, z))).differentiableAt)
      (fun s _ z _ ↦ (hasDerivAt_time_of_uncurry (hu_diff (s, z))).differentiableAt)
      (fun s _ z _ ↦ (hasFDerivAt_space_of_uncurry (hσ_diff (s, z))).differentiableAt)
      (fun s _ z _ ↦ (hasFDerivAt_space_of_uncurry (hu_diff (s, z))).differentiableAt)
      (fun s _ z _ ↦ (hasFDerivAt_space_of_uncurry (hH_diff (s, z))).differentiableAt)).mp ?_
    rw [hexp_σ]; exact hclass t U
  have hKH_log : ∀ t, SatisfiesLogKHBoundary 2 f t σ σ u u H H := fun t ↦ by
    refine (satisfiesKHBoundary_iff_logKHBoundary 2 f t σ σ u u H H).mp ?_
    rw [hexp_σ]; exact hKH t
  have hpb := flattenedMHD_of_logDensityMHD (γGas := 2) (χ := χ) (a := a) (I := univ)
    (f := f) (σPos := σ) (σNeg := σ) (uPos := u) (uNeg := u) (HPos := H) (HNeg := H)
    hχ (by norm_num) (fun s _ x' ↦ by dsimp only [a]; linarith [hf_bound s x'])
    (fun _ _ _ ↦ hf_smooth.differentiable (by simp) _)
    (fun _ _ _ _ ↦ hσ_diff _) (fun _ _ _ _ ↦ hu_diff _) (fun _ _ _ _ ↦ hH_diff _)
    (fun _ _ _ _ ↦ hσ_diff _) (fun _ _ _ _ ↦ hu_diff _) (fun _ _ _ _ ↦ hH_diff _)
    (fun t _ ↦ hlog t _) (fun t _ ↦ hlog t _) (fun t _ ↦ hKH_log t)
  let x : E3 := vec3 (Real.pi / 2) 0 (zStar - 1 / 2)
  have hx_mem : x ∈ upperHalfSpace := by
    rw [mem_upperHalfSpace]; simp [x]; linarith [hzStar_mem.1]
  have hx2_lt : |x 2 / (3 * (1 + a))| < 1 := by
    simp only [x, a, vec3_two]
    rw [abs_lt]; constructor <;> (ring_nf; linarith [hzStar_mem.1, hzStar_mem.2])
  have hχ_loc : ∀ᶠ y : E3 in 𝓝 x, χ (y 2 / (3 * (1 + a))) = 1 := by
    have hcont : ContinuousAt (fun y : E3 ↦ |y 2 / (3 * (1 + a))|) x :=
      (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.div_const _)).continuousAt
    exact (hcont.eventually (Iio_mem_nhds hx2_lt)).mono fun y hy ↦ hχ.2.2.2.1 _ hy.le
  have hψ_loc : ∀ᶠ p : ℝ × E3 in 𝓝 (0, x), ψ p.1 p.2 = (1 / 2 : ℝ) * Real.sin (p.2 0) := by
    have hcont : ContinuousAt (fun p : ℝ × E3 ↦ p.2) (0, x) := continuousAt_snd
    filter_upwards [hcont.eventually hχ_loc] with p hp
    simp [ψ, hp, f]
  have hψ_space_loc : ∀ᶠ y : E3 in 𝓝 x, ψ 0 y = (1 / 2 : ℝ) * Real.sin (y 0) :=
    ((continuousAt_const : ContinuousAt (fun _ : E3 ↦ (0 : ℝ)) x).prodMk
      continuousAt_id).eventually hψ_loc
  have hJ_val : flatteningJacobian ψ 0 x = 1 := by
    rw [flatteningJacobian_def, partialDeriv3_def, partialDeriv_def]
    have h0 : (fun s : ℝ ↦ ψ 0 (x + s • EuclideanSpace.single 2 1)) =ᶠ[𝓝 0]
        fun _ ↦ (1 / 2 : ℝ) * Real.sin (x 0) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single 2 (1 : ℝ)) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      filter_upwards [hcont.eventually (by simpa using hψ_space_loc)] with s hs
      simpa using hs
    rw [h0.deriv_eq]; simp
  have hψ_smooth : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    contDiff_uncurry_frontExtension hχ hf_smooth
  have hfmap : ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ (p.1, flatteningMap χ a f p.1 p.2)) := by
    refine contDiff_fst.prodMk (contDiff_piLp' 2 fun i ↦ ?_); fin_cases i
    · change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ p.2 0)
      exact (contDiff_piLp_apply 2 (i := 0)).comp contDiff_snd
    · change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ p.2 1)
      exact (contDiff_piLp_apply 2 (i := 1)).comp contDiff_snd
    · change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ p.2 2 + ψ p.1 p.2)
      exact ((contDiff_piLp_apply 2 (i := 2)).comp contDiff_snd).add hψ_smooth
  have hh_smooth : ContDiff ℝ 2 (Function.uncurry hPos) :=
    (hσ_smooth.comp hfmap).of_le (by simp)
  have hv_smooth : ContDiff ℝ 2 (Function.uncurry vPos) := by
    change ContDiff ℝ 2 (fun _ : ℝ × E3 ↦ (0 : E3)); exact contDiff_const
  have hB_smooth : ContDiff ℝ 2 (Function.uncurry BPos) :=
    (hH_smooth.comp hfmap).of_le (by simp)
  have hwave := flattened_logDensity_wave isOpen_upperHalfSpace univ_mem (mem_univ 0)
    (hψ_smooth.of_le (by simp)) hh_smooth hv_smooth hB_smooth hx_mem
    (by rw [hJ_val]; exact one_ne_zero) hpb.1
  have hcomm_ne : ∑ k : Fin 3, ∑ i : Fin 3,
      directionalDeriv ((Real.exp (hPos 0 x))⁻¹ • modifiedMag ψ 0 (BPos 0) x)
        (fun y ↦ invJacobianMatrix ψ 0 y k i) x * partialDeriv k (fun y ↦ BPos 0 y i) x ≠ 0 := by
    have hA_loc : ∀ᶠ y : E3 in 𝓝 x, ∀ k i : Fin 3, invJacobianMatrix ψ 0 y k i =
        if k = 2 ∧ i = 0 then -(1 / 2 : ℝ) * Real.cos (y 0)
        else if k = i then 1 else 0 := by
      have hopen : ∀ᶠ y : E3 in 𝓝 x, ∀ᶠ z : E3 in 𝓝 y,
          ψ 0 z = (1 / 2 : ℝ) * Real.sin (z 0) := eventually_eventually_nhds.mpr hψ_space_loc
      filter_upwards [hopen] with y hy
      have hdp0 : partialDeriv 0 (ψ 0) y = (1 / 2 : ℝ) * Real.cos (y 0) := by
        rw [partialDeriv_def]
        have hev : (fun s : ℝ ↦ ψ 0 (y + s • EuclideanSpace.single 0 1)) =ᶠ[𝓝 0]
            fun s ↦ (1 / 2 : ℝ) * Real.sin (y 0 + s) := by
          have hcont : ContinuousAt (fun s : ℝ ↦ y + s • EuclideanSpace.single 0 (1 : ℝ)) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          filter_upwards [hcont.eventually (by simpa using hy)] with s hs
          simpa using hs
        rw [hev.deriv_eq]
        have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin (y 0 + s))
            ((1 / 2 : ℝ) * Real.cos (y 0 + 0)) 0 := by
          have hl : HasDerivAt (fun s : ℝ ↦ y 0 + s) (0 + 1) 0 :=
            (hasDerivAt_const 0 (y 0)).add (hasDerivAt_id 0)
          simpa using ((Real.hasDerivAt_sin (y 0 + 0)).comp 0 hl).const_mul (1 / 2 : ℝ)
        simpa using hd.deriv
      have hdp1 : partialDeriv 1 (ψ 0) y = 0 := by
        rw [partialDeriv_def]
        have hev : (fun s : ℝ ↦ ψ 0 (y + s • EuclideanSpace.single 1 1)) =ᶠ[𝓝 0]
            fun _ ↦ (1 / 2 : ℝ) * Real.sin (y 0) := by
          have hcont : ContinuousAt (fun s : ℝ ↦ y + s • EuclideanSpace.single 1 (1 : ℝ)) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          filter_upwards [hcont.eventually (by simpa using hy)] with s hs
          simpa using hs
        rw [hev.deriv_eq]; simp
      have hdp2 : partialDeriv 2 (ψ 0) y = 0 := by
        rw [partialDeriv_def]
        have hev : (fun s : ℝ ↦ ψ 0 (y + s • EuclideanSpace.single 2 1)) =ᶠ[𝓝 0]
            fun _ ↦ (1 / 2 : ℝ) * Real.sin (y 0) := by
          have hcont : ContinuousAt (fun s : ℝ ↦ y + s • EuclideanSpace.single 2 (1 : ℝ)) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          filter_upwards [hcont.eventually (by simpa using hy)] with s hs
          simpa using hs
        rw [hev.deriv_eq]; simp
      intro k i; fin_cases k <;> fin_cases i <;>
        simp [invJacobianMatrix_def, hdp0, hdp1, hdp2]
    have hB0_x : BPos 0 x = vec3 (b zStar / 2) 0 0 := by
      have hx0 : ψ 0 x = 1 / 2 := by
        have hpx := hψ_space_loc.self_of_nhds
        rw [hpx]; simp [x, Real.sin_pi_div_two]
      have hz3 : (flatteningMap χ a f 0 x) 2 = zStar := by
        rw [flatteningMap_two, show frontExtension χ a f 0 x = ψ 0 x from rfl, hx0]
        simp only [x, vec3_two]; ring
      simp [BPos, flatteningPullback_apply, H, hz3]
    have hmodB_x : modifiedMag ψ 0 (BPos 0) x = vec3 (b zStar / 2) 0 0 := by
      have hcos : Real.cos (x 0) = 0 := by simp [x, Real.cos_pi_div_two]
      have hAx := hA_loc.self_of_nhds
      ext i
      rw [modifiedMag_def]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hAx, hcos, mul_zero, hB0_x]
      fin_cases i <;> simp
    let W := (Real.exp (hPos 0 x))⁻¹ • modifiedMag ψ 0 (BPos 0) x
    have hW_val : W = vec3 ((Real.exp (hPos 0 x))⁻¹ * (b zStar / 2)) 0 0 := by
      ext i; fin_cases i <;> simp [W, hmodB_x]
    have hdA : ∀ k i : Fin 3, directionalDeriv W (fun y ↦ invJacobianMatrix ψ 0 y k i) x =
        if k = 2 ∧ i = 0 then ((Real.exp (hPos 0 x))⁻¹ * (b zStar / 2)) * (1 / 2 : ℝ) else 0 :=
      fun k i ↦ by
        let g : E3 → ℝ := fun y ↦
          if k = 2 ∧ i = 0 then -(1 / 2 : ℝ) * Real.cos (y 0)
          else if k = i then 1 else 0
        have hev_y : (fun y ↦ invJacobianMatrix ψ 0 y k i) =ᶠ[𝓝 x] g :=
          hA_loc.mono fun y hy ↦ hy k i
        have hg_d : DifferentiableAt ℝ g x := by
          dsimp only [g]; split_ifs
          · exact (differentiableAt_const _).mul
              ((Real.differentiableAt_cos).comp x (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt)
          · exact differentiableAt_const _
          · exact differentiableAt_const _
        rw [directionalDeriv_def, hev_y.fderiv_eq, ← (hasDerivAt_line (v := W) hg_d).deriv]
        by_cases hki : k = 2 ∧ i = 0
        · have hg_eq : (fun s : ℝ ↦ g (x + s • W)) = fun s ↦
              -(1 / 2 : ℝ) * Real.cos (x 0 + s * ((Real.exp (hPos 0 x))⁻¹ * (b zStar / 2))) :=
            funext fun s ↦ by simp [g, hki, hW_val]
          rw [hg_eq]
          have hc_d : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) *
                Real.cos (x 0 + s * ((Real.exp (hPos 0 x))⁻¹ * (b zStar / 2))))
              (-(1 / 2 : ℝ) * (-Real.sin (x 0) *
                ((Real.exp (hPos 0 x))⁻¹ * (b zStar / 2)))) 0 := by
            have hl : HasDerivAt
                (fun s : ℝ ↦ x 0 + s * ((Real.exp (hPos 0 x))⁻¹ * (b zStar / 2)))
                ((Real.exp (hPos 0 x))⁻¹ * (b zStar / 2)) 0 :=
              (((hasDerivAt_id (0 : ℝ)).mul_const
                ((Real.exp (hPos 0 x))⁻¹ * (b zStar / 2))).const_add (x 0)).congr_deriv (one_mul _)
            simpa using ((Real.hasDerivAt_cos (x 0 + 0 * _)).comp 0 hl).const_mul (-(1 / 2 : ℝ))
          rw [hc_d.deriv]; simp [hki, x, Real.sin_pi_div_two]; ring
        · have hg_eq : (fun s : ℝ ↦ g (x + s • W)) = fun _ ↦ if k = i then (1 : ℝ) else 0 :=
            funext fun s ↦ by simp [g, hki]
          rw [hg_eq, deriv_const]; simp [hki]
    have hdB20 : partialDeriv 2 (fun y ↦ BPos 0 y 0) x = deriv b zStar / 2 := by
      rw [partialDeriv_def]
      have hev : (fun s : ℝ ↦ BPos 0 (x + s • EuclideanSpace.single 2 1) 0) =ᶠ[𝓝 0]
          fun s : ℝ ↦ b (zStar + s) / 2 := by
        have hcont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single 2 (1 : ℝ)) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        filter_upwards [hcont.eventually (by simpa using hψ_space_loc)] with s hs
        have hmap2 :
            (flatteningMap χ a f 0 (x + s • EuclideanSpace.single 2 1)) 2 = zStar + s := by
          simp only [flatteningMap_def, show frontExtension χ a f 0 _ = ψ 0 _ from rfl, hs]
          simp [x, Real.sin_pi_div_two]; ring
        simp [BPos, flatteningPullback_apply, H, hmap2]
      rw [hev.deriv_eq]
      have hshift : HasDerivAt (fun s : ℝ ↦ b (zStar + s) / 2) (deriv b zStar / 2) 0 := by
        have hl : HasDerivAt (fun s : ℝ ↦ zStar + s) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add zStar
        have hb_at : HasDerivAt b (deriv b (zStar + 0)) (zStar + 0) :=
          (hb_diff (zStar + 0)).hasDerivAt
        simpa using (hb_at.comp 0 hl).div_const 2
      exact hshift.deriv
    simp only [Fin.sum_univ_three]
    change (directionalDeriv W _ x * _ + directionalDeriv W _ x * _ + directionalDeriv W _ x * _) +
      (directionalDeriv W _ x * _ + directionalDeriv W _ x * _ + directionalDeriv W _ x * _) +
      (directionalDeriv W _ x * _ + directionalDeriv W _ x * _ + directionalDeriv W _ x * _) ≠ 0
    rw [hdA 0 0, hdA 0 1, hdA 0 2, hdA 1 0, hdA 1 1, hdA 1 2, hdA 2 0, hdA 2 1, hdA 2 2]
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      zero_mul, add_zero, zero_add]
    rw [hdB20]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (Real.exp_ne_zero _))
      (div_ne_zero hb_zStar_ne two_ne_zero)) (by norm_num)) (div_ne_zero hdb_zStar_ne two_ne_zero)
  refine ⟨2, a, χ, f, ρ, ρ, hPos, hPos, u, u, H, H, vPos, vPos, BPos, BPos, x,
    by norm_num, by norm_num, by norm_num, hχ, hf_smooth, fun t x' ↦ by linarith [hf_bound t x'],
    hρ_smooth, hρ_smooth, contDiff_const, contDiff_const, hH_smooth, hH_smooth,
    rfl, rfl, rfl, rfl, rfl, rfl,
    fun t z ↦ ⟨hρ_pos t z, hρ_pos t z⟩, fun t ↦ hclass t _, fun t ↦ hclass t _, hKH, hpb.1,
    hpb.2.1, fun t ↦ hpb.2.2 t (mem_univ t), hx_mem, by rw [hJ_val]; exact one_ne_zero, ?_⟩
  rw [hwave]
  change waveForceF 2 ψ hPos vPos BPos 0 x ≠ printedWaveForceF 2 ψ hPos vPos BPos 0 x
  rw [waveForceF_def, printedWaveForceF_def]
  intro heq
  apply hcomm_ne
  linarith

/-- Smooth, strictly positive-density compressible MHD current-vortex-sheet solution on
$(-1/2, 1/2)$ satisfying all standing physical and regularity assumptions on which the printed
formula `printedWaveForceG` differs from the true left-hand side of the flattened magnetic-field
wave equation. -/
theorem exists_smooth_mhd_counterexample_printed_waveForceG :
    ∃ (γGas a : ℝ) (χ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ρPos ρNeg hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (uPos uNeg HPos HNeg vPos vNeg BPos BNeg :
        ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)),
      1 < γGas ∧ 0 ≤ a ∧ a ≤ 1 ∧ IsAdmissibleCutoff χ ∧
      ContDiff ℝ ∞ (Function.uncurry f) ∧ (∀ t x', |f t x'| < 1) ∧
      ContDiff ℝ ∞ (Function.uncurry ρPos) ∧ ContDiff ℝ ∞ (Function.uncurry ρNeg) ∧
      ContDiff ℝ ∞ (Function.uncurry uPos) ∧ ContDiff ℝ ∞ (Function.uncurry uNeg) ∧
      ContDiff ℝ ∞ (Function.uncurry HPos) ∧ ContDiff ℝ ∞ (Function.uncurry HNeg) ∧
      hPos = flatteningPullback χ a f (fun t z ↦ Real.log (ρPos t z)) ∧
      hNeg = flatteningPullback χ a f (fun t z ↦ Real.log (ρNeg t z)) ∧
      vPos = flatteningPullback χ a f uPos ∧ vNeg = flatteningPullback χ a f uNeg ∧
      BPos = flatteningPullback χ a f HPos ∧ BNeg = flatteningPullback χ a f HNeg ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ z, 0 < ρPos t z ∧ 0 < ρNeg t z) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), IsClassicalMHDSolutionOn (fun ρ ↦ ρ ^ γGas) {t}
        (movingUpperDomain f t) ρPos uPos HPos) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), IsClassicalMHDSolutionOn (fun ρ ↦ ρ ^ γGas) {t}
        (movingLowerDomain f t) ρNeg uNeg HNeg) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        SatisfiesKHBoundary (fun ρ ↦ ρ ^ γGas) f t ρPos ρNeg uPos uNeg HPos HNeg) ∧
      IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) (Ioo (-1 / 2 : ℝ) (1 / 2))
        upperHalfSpace hPos vPos BPos ∧
      IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) (Ioo (-1 / 2 : ℝ) (1 / 2))
        lowerHalfSpace hNeg vNeg BNeg ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        SatisfiesFlattenedKHBoundary γGas f t hPos hNeg vPos vNeg BPos BNeg) ∧
      x ∈ upperHalfSpace ∧ flatteningJacobian (frontExtension χ a f) 0 x ≠ 0 ∧
      flattenedConvectiveOp (frontExtension χ a f) vPos
          (fun s y ↦ flattenedConvectiveOp (frontExtension χ a f) vPos BPos s y) 0 x -
        flattenedConvectiveOp (frontExtension χ a f) vPos
          (fun s y ↦ flattenedConvectiveOp (frontExtension χ a f) vPos hPos s y) 0 x •
          BPos 0 x +
        logSoundSpeedSq γGas (hPos 0 x) •
          directionalDeriv (modifiedMag (frontExtension χ a f) 0 (BPos 0) x)
            (flattenedGrad (frontExtension χ a f) 0 (hPos 0)) x +
        (Real.exp (hPos 0 x))⁻¹ •
          directionalDeriv (modifiedMag (frontExtension χ a f) 0 (BPos 0) x)
            (flattenedGrad (frontExtension χ a f) 0 (fun y ↦ ‖BPos 0 y‖ ^ 2 / 2)) x -
        (Real.exp (hPos 0 x))⁻¹ •
          directionalDeriv (modifiedMag (frontExtension χ a f) 0 (BPos 0) x)
            (fun y ↦ directionalDeriv
              (modifiedMag (frontExtension χ a f) 0 (BPos 0) y) (BPos 0) y) x ≠
        printedWaveForceG γGas (frontExtension χ a f) hPos vPos BPos 0 x := by
  obtain ⟨χ, hχ⟩ := exists_isAdmissibleCutoff
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := fun t ↦ 1 + t * b t
  have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.mul b.contDiff)
  have hφ_pos : ∀ t : ℝ, 0 < φ t := fun t ↦ by
    by_cases ht : |t| < 3 / 4
    · have hb0 : 0 ≤ b t := b.nonneg
      have hb1 : b t ≤ 1 := b.le_one
      obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
      change 0 < 1 + t * b t; nlinarith
    · push Not at ht
      have hb0 : b t = 0 := b.zero_of_le_dist (by simp [b, ht])
      simp [φ, hb0]
  let I : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2)
  have hφ_le_eq : ∀ s : ℝ, |s| ≤ 1 / 2 → φ s = 1 + s := fun s hs ↦ by
    have hb1 : b s = 1 := b.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, b]; linarith)
    simp [φ, hb1]
  have hφ_ev : ∀ s ∈ I, φ =ᶠ[𝓝 s] fun r ↦ 1 + r := fun s hs ↦ by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hφ_le_eq r (abs_le.mpr ⟨by linarith [hr.1], hr.2.le⟩)
  have hφ_eq : ∀ s ∈ I, φ s = 1 + s := fun s hs ↦ (hφ_ev s hs).self_of_nhds
  let f : ℝ → E2 → ℝ := fun _ _ ↦ 0
  let σ : ℝ → E3 → ℝ := fun t _ ↦ -Real.log (φ t)
  let ρ : ℝ → E3 → ℝ := fun t z ↦ Real.exp (σ t z)
  let u : ℝ → E3 → E3 := fun t z ↦ vec3 (z 0 * (φ t)⁻¹) 0 0
  let H : ℝ → E3 → E3 := fun t _ ↦ vec3 0 (φ t)⁻¹ 0
  let x : E3 := vec3 0 0 1
  have hf_zero : frontExtension χ 0 f = 0 := by ext s z; simp [f]
  have hρ_pos : ∀ t z, 0 < ρ t z := fun t z ↦ Real.exp_pos (σ t z)
  have hσ_smooth : ContDiff ℝ ∞ (Function.uncurry σ) := by
    change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ -Real.log (φ p.1))
    exact ((hφ_smooth.comp contDiff_fst).log fun p ↦ (hφ_pos p.1).ne').neg
  have hρ_smooth : ContDiff ℝ ∞ (Function.uncurry ρ) := hσ_smooth.exp
  have hu_smooth : ContDiff ℝ ∞ (Function.uncurry u) := by
    refine contDiff_piLp' 2 fun i ↦ ?_; fin_cases i
    · change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ p.2 0 * (φ p.1)⁻¹)
      exact ((contDiff_piLp_apply 2 (i := 0)).comp contDiff_snd).mul
        ((hφ_smooth.comp contDiff_fst).inv fun p ↦ (hφ_pos p.1).ne')
    · change ContDiff ℝ ∞ (fun _ : ℝ × E3 ↦ (0 : ℝ)); exact contDiff_const
    · change ContDiff ℝ ∞ (fun _ : ℝ × E3 ↦ (0 : ℝ)); exact contDiff_const
  have hH_smooth : ContDiff ℝ ∞ (Function.uncurry H) := by
    refine contDiff_piLp' 2 fun i ↦ ?_; fin_cases i
    · change ContDiff ℝ ∞ (fun _ : ℝ × E3 ↦ (0 : ℝ)); exact contDiff_const
    · change ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ (φ p.1)⁻¹)
      exact (hφ_smooth.comp contDiff_fst).inv fun p ↦ (hφ_pos p.1).ne'
    · change ContDiff ℝ ∞ (fun _ : ℝ × E3 ↦ (0 : ℝ)); exact contDiff_const
  have hσ_diff := hσ_smooth.differentiable (by simp)
  have hu_diff := hu_smooth.differentiable (by simp)
  have hH_diff := hH_smooth.differentiable (by simp)
  have hdiv_u : ∀ s ∈ I, ∀ z, spatialDiv (u s) z = (1 + s)⁻¹ := fun s hs z ↦ by
    have hu_x := (hasFDerivAt_space_of_uncurry (hu_diff (s, z))).differentiableAt
    rw [spatialDiv_eq_sum_partialDeriv hu_x, Fin.sum_univ_three]
    have hp0 : partialDeriv 0 (fun y ↦ u s y 0) z = (1 + s)⁻¹ := by
      rw [partialDeriv_def]
      have hlin : (fun r : ℝ ↦ u s (z + r • EuclideanSpace.single 0 1) 0) =
          fun r ↦ (z 0 + r) * (1 + s)⁻¹ := funext fun r ↦ by simp [u, hφ_eq s hs]
      rw [hlin]
      have hd : HasDerivAt (fun r : ℝ ↦ (z 0 + r) * (1 + s)⁻¹) ((0 + 1) * (1 + s)⁻¹) 0 :=
        ((hasDerivAt_const 0 (z 0)).add (hasDerivAt_id 0)).mul_const _
      exact hd.deriv.trans (by ring)
    have hp1 : partialDeriv 1 (fun y ↦ u s y 1) z = 0 := by rw [partialDeriv_def]; simp [u]
    have hp2 : partialDeriv 2 (fun y ↦ u s y 2) z = 0 := by rw [partialDeriv_def]; simp [u]
    rw [hp0, hp1, hp2]; ring
  have hdt_H : ∀ s ∈ I, ∀ z, deriv (fun r ↦ H r z) s = vec3 0 (-(1 + s)⁻¹ ^ 2) 0 :=
    fun s hs z ↦ by
      have hne : 1 + s ≠ 0 := by linarith [hs.1]
      have hd_inv : HasDerivAt (fun r : ℝ ↦ (1 + r)⁻¹) (-(1 + s)⁻¹ ^ 2) s := by
        have h := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).inv hne
        change HasDerivAt (fun r : ℝ ↦ (1 + r)⁻¹) _ s at h
        exact h.congr_deriv (by
          change -(0 + 1) / (1 + s) ^ 2 = _; rw [inv_pow, div_eq_mul_inv]; ring)
      have hevH : (fun r ↦ H r z) =ᶠ[𝓝 s] fun r ↦ vec3 0 (1 + r)⁻¹ 0 :=
        (hφ_ev s hs).mono fun r hr ↦ by simp [H, hr]
      have hvec := hasDerivAt_vec3 (hasDerivAt_const s (0 : ℝ)) hd_inv (hasDerivAt_const s (0 : ℝ))
      rw [hevH.deriv_eq, hvec.deriv]
  have hlog : ∀ t ∈ I, ∀ (U : Set E3), IsLogDensityMHDSolutionOn 2 {t} U σ u H := by
    intro t ht U; rw [isLogDensityMHDSolutionOn_def]; intro s hs z _
    rcases (mem_singleton_iff.mp hs).symm with rfl
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hne : 1 + t ≠ 0 := hpos.ne'
    have hu_x := (hasFDerivAt_space_of_uncurry (hu_diff (t, z))).differentiableAt
    have hd_inv : HasDerivAt (fun r : ℝ ↦ (1 + r)⁻¹) (-(1 + t)⁻¹ ^ 2) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).inv hne
      change HasDerivAt (fun r : ℝ ↦ (1 + r)⁻¹) _ t at h
      exact h.congr_deriv (by
        change -(0 + 1) / (1 + t) ^ 2 = _; rw [inv_pow, div_eq_mul_inv]; ring)
    have hdt_σ : deriv (fun r ↦ σ r z) t = -(1 + t)⁻¹ := by
      have hevσ : (fun r ↦ σ r z) =ᶠ[𝓝 t] fun r ↦ -Real.log (1 + r) :=
        (hφ_ev t ht).mono fun r hr ↦ by simp [σ, hr]
      have hd_l : HasDerivAt (fun r : ℝ ↦ -Real.log (1 + r)) (-(1 + t)⁻¹) t := by
        have h := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log hne).neg
        change HasDerivAt (fun r : ℝ ↦ -Real.log (1 + r)) _ t at h
        exact h.congr_deriv (by dsimp; ring)
      rw [hevσ.deriv_eq, hd_l.deriv]
    have hdt_u : deriv (fun r ↦ u r z) t = vec3 (-(z 0 * (1 + t)⁻¹ ^ 2)) 0 0 := by
      have hevu : (fun r ↦ u r z) =ᶠ[𝓝 t] fun r ↦ vec3 (z 0 * (1 + r)⁻¹) 0 0 :=
        (hφ_ev t ht).mono fun r hr ↦ by simp [u, hr]
      have h0 : HasDerivAt (fun r : ℝ ↦ z 0 * (1 + r)⁻¹) (-(z 0 * (1 + t)⁻¹ ^ 2)) t :=
        (hd_inv.const_mul (z 0)).congr_deriv (by ring)
      have hvec := hasDerivAt_vec3 h0 (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ))
      rw [hevu.deriv_eq, hvec.deriv]
    have hdir_u : directionalDeriv (u t z) (u t) z = vec3 (z 0 * (1 + t)⁻¹ ^ 2) 0 0 := by
      rw [directionalDeriv_def]
      have hd_line : HasDerivAt (fun r : ℝ ↦ u t (z + r • u t z))
          (vec3 (z 0 * (1 + t)⁻¹ ^ 2) 0 0) 0 := by
        have hlin : (fun r : ℝ ↦ u t (z + r • u t z)) =
            fun r ↦ vec3 ((z 0 + r * (z 0 * (1 + t)⁻¹)) * (1 + t)⁻¹) 0 0 :=
          funext fun r ↦ by ext i; fin_cases i <;> simp [u, hφ_eq t ht]
        rw [hlin]
        have hc0 : HasDerivAt (fun r : ℝ ↦ (z 0 + r * (z 0 * (1 + t)⁻¹)) * (1 + t)⁻¹)
            (z 0 * (1 + t)⁻¹ ^ 2) 0 := by
          have hd := ((hasDerivAt_const 0 (z 0)).add
            ((hasDerivAt_id 0).mul_const (z 0 * (1 + t)⁻¹))).mul_const (1 + t)⁻¹
          change HasDerivAt (fun r : ℝ ↦ (z 0 + r * (z 0 * (1 + t)⁻¹)) * (1 + t)⁻¹) _ 0 at hd
          exact hd.congr_deriv (by ring)
        exact hasDerivAt_vec3 hc0 (hasDerivAt_const 0 (0 : ℝ)) (hasDerivAt_const 0 (0 : ℝ))
      exact (hasDerivAt_line (v := u t z) hu_x).unique hd_line
    have hdir_Hu : directionalDeriv (H t z) (u t) z = 0 := by
      rw [directionalDeriv_def]
      have hline : (fun r : ℝ ↦ u t (z + r • H t z)) = fun _ ↦ u t z := funext fun r ↦ by
        ext i; fin_cases i <;> simp [u, H]
      exact (hasDerivAt_line (v := H t z) hu_x).unique (by rw [hline]; exact hasDerivAt_const 0 _)
    have hdir_σ : directionalDeriv (u t z) (σ t) z = 0 := by simp [σ]
    have hdir_H : directionalDeriv (H t z) (H t) z = 0 := by simp [H]
    have hdir_uH : directionalDeriv (u t z) (H t) z = 0 := by simp [H]
    have hgrad_σ : spatialGrad (σ t) z = 0 := by ext i; simp [σ, spatialGrad_def]
    have hgrad_Hsq : spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) z = 0 := by
      ext i; simp [H, spatialGrad_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdt_σ, hdir_σ, hdiv_u t ht z]; ring
    · rw [hdt_u, hdir_u, hdir_H, hgrad_σ, hgrad_Hsq]
      ext i; fin_cases i <;> simp
    · rw [hdt_H t ht z, hdir_uH, hdiv_u t ht z, hdir_Hu]
      ext i; fin_cases i
      · simp [H]
      · suffices -((1 + t) ^ 2)⁻¹ + (1 + t)⁻¹ * (1 + t)⁻¹ = 0 by simpa [H, hφ_eq t ht]
        rw [← inv_pow]; ring
      · simp [H]
    · simp [H]
  have hclass : ∀ t ∈ I, ∀ (U : Set E3),
      IsClassicalMHDSolutionOn (fun r : ℝ ↦ r ^ (2 : ℝ)) {t} U ρ u H :=
    fun t ht U ↦ (isClassicalMHDSolutionOn_iff_logDensity
      (fun s _ z _ ↦ (hasDerivAt_time_of_uncurry (hσ_diff (s, z))).differentiableAt)
      (fun s _ z _ ↦ (hasDerivAt_time_of_uncurry (hu_diff (s, z))).differentiableAt)
      (fun s _ z _ ↦ (hasFDerivAt_space_of_uncurry (hσ_diff (s, z))).differentiableAt)
      (fun s _ z _ ↦ (hasFDerivAt_space_of_uncurry (hu_diff (s, z))).differentiableAt)
      (fun s _ z _ ↦ (hasFDerivAt_space_of_uncurry (hH_diff (s, z))).differentiableAt)).mpr
      (hlog t ht U)
  have hKH : ∀ t ∈ I, SatisfiesKHBoundary (fun r : ℝ ↦ r ^ (2 : ℝ)) f t ρ ρ u u H H := by
    intro t _; rw [satisfiesKHBoundary_def]; intro y _
    have hn : frontNormal f t (tangentialProj y) = vec3 0 0 1 := by
      ext i; fin_cases i <;> simp [frontNormal_def, tangentialPartial_def, f]
    simp [hn, inner_eq_coord_sum', f, u, H]
  have hKH_log : ∀ t ∈ I, SatisfiesLogKHBoundary 2 f t σ σ u u H H :=
    fun t ht ↦ (satisfiesKHBoundary_iff_logKHBoundary 2 f t σ σ u u H H).mp (hKH t ht)
  have hpb := flattenedMHD_of_logDensityMHD (γGas := 2) (χ := χ) (a := 0) (I := I)
    (f := f) (σPos := σ) (σNeg := σ) (uPos := u) (uNeg := u) (HPos := H) (HNeg := H)
    hχ le_rfl (fun _ _ _ ↦ by simp [f])
    (fun _ _ _ ↦ by
      change DifferentiableAt ℝ (fun _ : ℝ × E2 ↦ (0 : ℝ)) _; exact differentiableAt_const _)
    (fun t _ z _ ↦ hσ_diff (t, z)) (fun t _ z _ ↦ hu_diff (t, z)) (fun t _ z _ ↦ hH_diff (t, z))
    (fun t _ z _ ↦ hσ_diff (t, z)) (fun t _ z _ ↦ hu_diff (t, z)) (fun t _ z _ ↦ hH_diff (t, z))
    (fun t ht ↦ hlog t ht _) (fun t ht ↦ hlog t ht _) hKH_log
  have hflat_map : ∀ s y, flatteningMap χ 0 f s y = y := fun s y ↦ by
    ext i; fin_cases i <;> simp [flatteningMap_def, f]
  have hh_eq : flatteningPullback χ 0 f σ = σ := by
    ext s y; simp [flatteningPullback_apply, hflat_map]
  have hv_eq : flatteningPullback χ 0 f u = u := by
    ext s y i; simp [flatteningPullback_apply, hflat_map]
  have hB_eq : flatteningPullback χ 0 f H = H := by
    ext s y i; simp [flatteningPullback_apply, hflat_map]
  have h0_mem : (0 : ℝ) ∈ I := by simp [I]; norm_num
  have hx_mem : x ∈ upperHalfSpace := by rw [mem_upperHalfSpace]; simp [x]
  have hJ_val : flatteningJacobian (frontExtension χ 0 f) 0 x = 1 := by
    rw [flatteningJacobian_def, partialDeriv3_def, partialDeriv_def, hf_zero]; simp
  have hwave := flattened_mag_wave isOpen_upperHalfSpace
    (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)) h0_mem
    (by rw [hf_zero]; exact contDiff_const)
    (by rw [hh_eq]; exact hσ_smooth.of_le (by simp))
    (by rw [hv_eq]; exact hu_smooth.of_le (by simp))
    (by rw [hB_eq]; exact hH_smooth.of_le (by simp))
    hx_mem (by rw [hJ_val]; exact one_ne_zero) hpb.1
  have hlog_ρ : (fun t z ↦ Real.log (ρ t z)) = σ :=
    funext fun t ↦ funext fun z ↦ Real.log_exp (σ t z)
  refine ⟨2, 0, χ, f, ρ, ρ, flatteningPullback χ 0 f σ, flatteningPullback χ 0 f σ,
    u, u, H, H, flatteningPullback χ 0 f u, flatteningPullback χ 0 f u,
    flatteningPullback χ 0 f H, flatteningPullback χ 0 f H, x,
    by norm_num, le_rfl, zero_le_one, hχ, contDiff_const, fun _ _ ↦ by simp [f],
    hρ_smooth, hρ_smooth, hu_smooth, hu_smooth, hH_smooth, hH_smooth,
    by rw [hlog_ρ], by rw [hlog_ρ], rfl, rfl, rfl, rfl,
    fun t _ z ↦ ⟨hρ_pos t z, hρ_pos t z⟩, fun t ht ↦ hclass t ht _, fun t ht ↦ hclass t ht _,
    hKH, hpb.1, hpb.2.1, hpb.2.2, hx_mem, by rw [hJ_val]; exact one_ne_zero, ?_⟩
  rw [hwave]
  intro heq
  have heq1 := congr_arg (fun w : E3 ↦ w 1) heq
  rw [waveForceG_def, printedWaveForceG_def, hf_zero, hh_eq, hv_eq, hB_eq] at heq1
  have hfdiv0 : flattenedDiv 0 0 (u 0) x = 1 := by
    have hu0_d := (hasFDerivAt_space_of_uncurry (hu_diff (0, x))).differentiableAt
    have heq_div : flattenedDiv 0 0 (u 0) x = spatialDiv (u 0) x := by
      rw [flattenedDiv_def, spatialDiv_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [flattenedGrad_zero_front, spatialGrad_apply, fderiv_coord3_apply hu0_d i]
    rw [heq_div, hdiv_u 0 h0_mem x]; norm_num
  have hconvB1 : flattenedConvectiveOp 0 u H 0 x 1 = -1 := by
    rw [flattenedConvectiveOp_apply, hdt_H 0 h0_mem x]
    have hd0 : directionalDeriv (modifiedVel 0 0 (u 0) x) (H 0) x = 0 := by simp [H]
    rw [hd0]; simp
  have hg_σ : flattenedGrad 0 0 (σ 0) x = 0 := flattenedGrad_const 0 0 (-Real.log (φ 0)) x
  have hg_H : flattenedGrad 0 0 (fun y ↦ ‖H 0 y‖ ^ 2 / 2) x = 0 :=
    flattenedGrad_const 0 0 (‖vec3 0 (φ 0)⁻¹ 0‖ ^ 2 / 2) x
  have hd_H : directionalDeriv (modifiedMag 0 0 (H 0) x) (H 0) x = 0 := by simp [H]
  rw [hfdiv0, hg_σ, hg_H, hd_H] at heq1
  simp only [one_smul, smul_zero, sub_zero, add_zero, PiLp.add_apply, PiLp.sub_apply,
    PiLp.neg_apply, hconvB1] at heq1
  linarith

end Papers.arxiv_2504_18303
