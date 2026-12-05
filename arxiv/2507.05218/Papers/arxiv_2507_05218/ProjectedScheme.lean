module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2507_05218.DirectionalSplitting
public import Papers.arxiv_2507_05218.SymmetryNetworks

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissibility Projection, Discrete Maximum Principle, and Final VOF-ML Flux

Formalization of Section 3.2 (`\label{sec:non-neg}`) of Moreno Pintore and Bruno Després,
*A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction*
(`arXiv:2507.05218v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- **Repaired sweep-wise discrete maximum principle (Lemma 3.3 `\label{eq:nm4}`)**:
  `sweepX_mem_Icc`, `sweepY_mem_Icc`, `sweepZ_mem_Icc`, `splitStep3D_mem_Icc`,
  `sweepXSigned_mem_Icc`, `sweepYSigned_mem_Icc`, `sweepZSigned_mem_Icc`.
- **Compiled discrepancy counterexamples (Section 3.2, lines 833–897)**:
  `centerStencilIdx1`, `counterexampleReLUANN`, `inDim_counterexampleReLUANN`,
  `outDim_counterexampleReLUANN`, `hasPosDims_counterexampleReLUANN`,
  `vofmlRawFluxANN_counterexampleReLUANN`, `exists_counterexample_literal_lemma_final_bounds`,
  `exists_counterexample_postupdate_upwind_admissibility`.
- **Projected and final symmetrized VOF-ML flux (Definition 3.5 `\label{eq:fflux}`)**:
  `vofmlProjectedFlux`, `vofmlProjectedFlux_def`, `vofmlProjectedFlux_eq_projIcc`,
  `vofmlProjectedFluxANN`, `vofmlProjectedFlux_mem_fluxBounds`, `vofmlProjectedFlux_of_eq_zero`,
  `vofmlProjectedFlux_of_eq_one`, `vofmlProjectedFlux_add_complement`, `vofmlFinalFlux`,
  `vofmlFinalFlux_def`, `vofmlFinalFluxANN`, `vofmlFinalFluxANN_def`,
  `vofmlFinalFluxANN_eq_vofmlFinalFlux`, `vofmlFinalFlux_mem_fluxBounds`,
  `vofmlFinalFluxANN_mem_fluxBounds`, `vofmlFinalFlux_add_complement`,
  `vofmlFinalFluxANN_add_complement`.
- **Full 3-sweep VOF-ML scheme, conservation, fluid-switch equivariance, and witness**:
  `vofmlSplitStep3D`, `vofmlSplitStep3DSigned`, `vofmlSplitStep3D_sweeps_mem_Icc`,
  `vofmlSplitStep3D_mem_Icc`, `iterate_vofmlSplitStep3D_mem_Icc`, `vofmlSplitStep3D_ann_mem_Icc`,
  `vofmlSplitStep3D_finalANN_mem_Icc`, `vofmlSplitStep3DSigned_mem_Icc`, `sum_vofmlSplitStep3D`,
  `sum_iterate_vofmlSplitStep3D`, `sum_vofmlSplitStep3DSigned`,
  `complementField_vofmlSplitStep3D_final`, `complementField_vofmlSplitStep3D_finalANN`,
  `test1Grid4_vofmlSplitStep3D_witness`.

## Source correspondence

From `main.tex` (`arXiv:2507.05218v1`):

- Section 3.2 (Lemma 3.3 `\label{eq:nm4}`, lines 833–876, Remark 3.4, lines 878–897):
  `sweepX_mem_Icc`, `sweepY_mem_Icc`, `sweepZ_mem_Icc`, `splitStep3D_mem_Icc`,
  `exists_counterexample_literal_lemma_final_bounds`,
  `exists_counterexample_postupdate_upwind_admissibility`.
- Section 3.2 (Definition 3.5 `\label{eq:fflux}`, lines 905–913): `vofmlProjectedFlux`,
  `vofmlProjectedFlux_eq_projIcc`, `vofmlFinalFlux`, `vofmlFinalFluxANN`,
  `vofmlFinalFluxANN_eq_vofmlFinalFlux`, `vofmlFinalFlux_add_complement`,
  `vofmlFinalFluxANN_add_complement`, `vofmlSplitStep3D`, `vofmlSplitStep3DSigned`,
  `vofmlSplitStep3D_mem_Icc`, `vofmlSplitStep3D_finalANN_mem_Icc`,
  `vofmlSplitStep3DSigned_mem_Icc`, `complementField_vofmlSplitStep3D_finalANN`,
  `test1Grid4_vofmlSplitStep3D_witness`.

## Formalization notes

Two compiled statement discrepancies in `arXiv:2507.05218v1` Section 3.2 (lines 833–897) are
witnessed on `ZMod 3 → ZMod 3 → ZMod 3 → ℝ`:

1. Lemma 3.3 (lines 833–846, `\label{eq:nm4}`) imposes flux bounds only on the initial data,
   post-$x$-sweep data $\alpha^x$, and $x$-face fluxes while concluding $0 \le \overline{\alpha}
   \le 1$ after all three directional sweeps (`exists_counterexample_literal_lemma_final_bounds`).
2. Both `\label{eq:nm4}` (lines 840–842) and the following remark (lines 888–896) print post-update
   $\alpha^x_{i,j,k}$ rather than pre-update $\alpha_{i,j,k}$ inside $m^x_{i,j,k}$ and
   $M^x_{i,j,k}$; under post-update $\alpha^x_{i,j,k}$, the upwind choice
   $\alpha_{i+1/2,j,k} = \alpha_{i,j,k}$ violates the upper bound
   (`exists_counterexample_postupdate_upwind_admissibility`).
-/

public section

namespace Papers.arxiv_2507_05218

/-! ### 1. Sweep-Wise Discrete Maximum Principle (Repaired Lemma 3.3) -/

section SweepBounds

private lemma sweep_pointwise_mem_Icc {β a fOut fIn : ℝ} (hβ0 : 0 ≤ β) (ha : a ∈ Set.Icc 0 1)
    (hfOut : fOut ∈ Set.Icc (fluxLowerBound β a) (fluxUpperBound β a)) (hfIn : fIn ∈ Set.Icc 0 1) :
    a - β * (fOut - fIn) ∈ Set.Icc 0 1 := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ
  · simpa using ha
  · have hnm := (mem_fluxBounds_iff_nm4 hβ).mp hfOut
    have h1 : β * fOut ≤ a := by
      have hmul := mul_le_mul_of_nonneg_left hnm.1.2 hβ.le
      rwa [one_div, mul_inv_cancel_left₀ hβ.ne'] at hmul
    have h2 : β * (1 - fOut) ≤ 1 - a := by
      have hmul := mul_le_mul_of_nonneg_left hnm.2.2 hβ.le
      rwa [one_div, mul_inv_cancel_left₀ hβ.ne'] at hmul
    exact ⟨by nlinarith [hfIn.1], by nlinarith [hfIn.2]⟩

variable {I : Type*} [AddCommGroup I] [One I]

/-- Sharp 1D `x`-sweep bound preservation under `0 ≤ βx` and pre-update admissibility. -/
theorem sweepX_mem_Icc {βx : ℝ} (hβ0 : 0 ≤ βx) {α fluxX : I → I → I → ℝ}
    (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1)
    (hflux : ∀ i j k, fluxX i j k ∈ Set.Icc (fluxLowerBound βx (α i j k))
      (fluxUpperBound βx (α i j k))) (i j k : I) : sweepX βx α fluxX i j k ∈ Set.Icc 0 1 := by
  rw [sweepX_apply]
  exact sweep_pointwise_mem_Icc hβ0 (hα i j k) (hflux i j k)
    (fluxBounds_subset_Icc_zero_one _ _ (hflux (i - 1) j k))

/-- Sharp 1D `y`-sweep bound preservation under `0 ≤ βy` and pre-update admissibility. -/
theorem sweepY_mem_Icc {βy : ℝ} (hβ0 : 0 ≤ βy) {α fluxY : I → I → I → ℝ}
    (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1)
    (hflux : ∀ i j k, fluxY i j k ∈ Set.Icc (fluxLowerBound βy (α i j k))
      (fluxUpperBound βy (α i j k))) (i j k : I) : sweepY βy α fluxY i j k ∈ Set.Icc 0 1 := by
  rw [sweepY_apply]
  exact sweep_pointwise_mem_Icc hβ0 (hα i j k) (hflux i j k)
    (fluxBounds_subset_Icc_zero_one _ _ (hflux i (j - 1) k))

/-- Sharp 1D `z`-sweep bound preservation under `0 ≤ βz` and pre-update admissibility. -/
theorem sweepZ_mem_Icc {βz : ℝ} (hβ0 : 0 ≤ βz) {α fluxZ : I → I → I → ℝ}
    (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1)
    (hflux : ∀ i j k, fluxZ i j k ∈ Set.Icc (fluxLowerBound βz (α i j k))
      (fluxUpperBound βz (α i j k))) (i j k : I) : sweepZ βz α fluxZ i j k ∈ Set.Icc 0 1 := by
  rw [sweepZ_apply]
  exact sweep_pointwise_mem_Icc hβ0 (hα i j k) (hflux i j k)
    (fluxBounds_subset_Icc_zero_one _ _ (hflux i j (k - 1)))

/-- Repaired three-sweep discrete maximum principle: `splitStep3D` preserves `[0, 1]` whenever
initial data are in `[0, 1]`, `0 ≤ βx, βy, βz`, and each sweep's fluxes satisfy pre-update
admissibility bounds relative to that sweep's input field. -/
theorem splitStep3D_mem_Icc {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hy0 : 0 ≤ βy) (hz0 : 0 ≤ βz)
    {α fluxX fluxY fluxZ : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1)
    (hfx : ∀ i j k, fluxX i j k ∈ Set.Icc (fluxLowerBound βx (α i j k))
      (fluxUpperBound βx (α i j k)))
    (hfy : ∀ i j k, fluxY i j k ∈ Set.Icc (fluxLowerBound βy (sweepX βx α fluxX i j k))
      (fluxUpperBound βy (sweepX βx α fluxX i j k)))
    (hfz : ∀ i j k, fluxZ i j k ∈
      Set.Icc (fluxLowerBound βz (sweepY βy (sweepX βx α fluxX) fluxY i j k))
        (fluxUpperBound βz (sweepY βy (sweepX βx α fluxX) fluxY i j k)))
    (i j k : I) : splitStep3D βx βy βz α fluxX fluxY fluxZ i j k ∈ Set.Icc 0 1 := by
  rw [splitStep3D_apply]
  exact sweepZ_mem_Icc hz0 (sweepY_mem_Icc hy0 (sweepX_mem_Icc hx0 hα hfx) hfy) hfz i j k

/-- Bound preservation for signed `x`-direction sweeps under pre-update admissibility. -/
theorem sweepXSigned_mem_Icc (cx : ℝ) {α fluxPos fluxNeg : I → I → I → ℝ}
    (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1)
    (hfPos : ∀ i j k, fluxPos i j k ∈ Set.Icc (fluxLowerBound |cx| (α i j k))
      (fluxUpperBound |cx| (α i j k)))
    (hfNeg : ∀ i j k, fluxNeg i j k ∈ Set.Icc (fluxLowerBound |cx| (α i j k))
      (fluxUpperBound |cx| (α i j k))) (i j k : I) :
    sweepXSigned cx α fluxPos fluxNeg i j k ∈ Set.Icc 0 1 := by
  rcases le_or_gt 0 cx with hsign | hsign
  · rw [sweepXSigned_of_nonneg hsign]; rw [abs_of_nonneg hsign] at hfPos
    exact sweepX_mem_Icc hsign hα hfPos i j k
  · rw [sweepXSigned_of_neg hsign, sweepXNeg_apply]; rw [abs_of_neg hsign] at hfNeg
    exact sweep_pointwise_mem_Icc (by linarith) (hα i j k) (hfNeg i j k)
      (fluxBounds_subset_Icc_zero_one _ _ (hfNeg (i + 1) j k))

/-- Bound preservation for signed `y`-direction sweeps under pre-update admissibility. -/
theorem sweepYSigned_mem_Icc (cy : ℝ) {α fluxPos fluxNeg : I → I → I → ℝ}
    (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1)
    (hfPos : ∀ i j k, fluxPos i j k ∈ Set.Icc (fluxLowerBound |cy| (α i j k))
      (fluxUpperBound |cy| (α i j k)))
    (hfNeg : ∀ i j k, fluxNeg i j k ∈ Set.Icc (fluxLowerBound |cy| (α i j k))
      (fluxUpperBound |cy| (α i j k))) (i j k : I) :
    sweepYSigned cy α fluxPos fluxNeg i j k ∈ Set.Icc 0 1 := by
  rcases le_or_gt 0 cy with hsign | hsign
  · rw [sweepYSigned_of_nonneg hsign]; rw [abs_of_nonneg hsign] at hfPos
    exact sweepY_mem_Icc hsign hα hfPos i j k
  · rw [sweepYSigned_of_neg hsign, sweepYNeg_apply]; rw [abs_of_neg hsign] at hfNeg
    exact sweep_pointwise_mem_Icc (by linarith) (hα i j k) (hfNeg i j k)
      (fluxBounds_subset_Icc_zero_one _ _ (hfNeg i (j + 1) k))

/-- Bound preservation for signed `z`-direction sweeps under pre-update admissibility. -/
theorem sweepZSigned_mem_Icc (cz : ℝ) {α fluxPos fluxNeg : I → I → I → ℝ}
    (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1)
    (hfPos : ∀ i j k, fluxPos i j k ∈ Set.Icc (fluxLowerBound |cz| (α i j k))
      (fluxUpperBound |cz| (α i j k)))
    (hfNeg : ∀ i j k, fluxNeg i j k ∈ Set.Icc (fluxLowerBound |cz| (α i j k))
      (fluxUpperBound |cz| (α i j k))) (i j k : I) :
    sweepZSigned cz α fluxPos fluxNeg i j k ∈ Set.Icc 0 1 := by
  rcases le_or_gt 0 cz with hsign | hsign
  · rw [sweepZSigned_of_nonneg hsign]; rw [abs_of_nonneg hsign] at hfPos
    exact sweepZ_mem_Icc hsign hα hfPos i j k
  · rw [sweepZSigned_of_neg hsign, sweepZNeg_apply]; rw [abs_of_neg hsign] at hfNeg
    exact sweep_pointwise_mem_Icc (by linarith) (hα i j k) (hfNeg i j k)
      (fluxBounds_subset_Icc_zero_one _ _ (hfNeg i j (k + 1)))

end SweepBounds

/-! ### 2. Compiled Discrepancy Counterexamples (Section 3.2) -/

section Counterexamples

/-- Index in `Fin ((2 * 1 + 1)^3 + 1)` for the central cell `(1, 1, 1)` of a `3 × 3 × 3` stencil. -/
def centerStencilIdx1 : Fin ((2 * 1 + 1) ^ 3 + 1) :=
  (stencilFin3Equiv (2 * 1 + 1) (1, 1, 1)).castSucc

lemma centerStencilIdx1_def :
    centerStencilIdx1 = (stencilFin3Equiv (2 * 1 + 1) (1, 1, 1)).castSucc := by rfl

/-- Explicit two-layer ReLU `NeuralNetwork.ANN` with architecture `[28, 1, 1]` and strictly
positive layer dimensions realizing `(s, β) ↦ relu (2 - 4 * s 1 1 1)`. -/
def counterexampleReLUANN : NeuralNetwork.ANN :=
  ⟨(2 * 1 + 1) ^ 3 + 1, 1,
    NeuralNetwork.ANNChain.cons (k := 1)
      ⟨Matrix.of fun _ j ↦ if j = centerStencilIdx1 then (-4 : ℝ) else 0, fun _ ↦ (2 : ℝ)⟩
      (NeuralNetwork.ANNChain.single
        (⟨Matrix.of fun _ _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)⟩ : NeuralNetwork.AffineLayer 1 1))⟩

lemma counterexampleReLUANN_def :
    counterexampleReLUANN =
      ⟨(2 * 1 + 1) ^ 3 + 1, 1,
        NeuralNetwork.ANNChain.cons (k := 1)
          ⟨Matrix.of fun _ j ↦ if j = centerStencilIdx1 then (-4 : ℝ) else 0, fun _ ↦ (2 : ℝ)⟩
          (NeuralNetwork.ANNChain.single
            (⟨Matrix.of fun _ _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)⟩ : NeuralNetwork.AffineLayer 1 1))⟩ :=
  by rfl

@[simp, grind =] lemma inDim_counterexampleReLUANN :
    counterexampleReLUANN.inDim = (2 * 1 + 1) ^ 3 + 1 := by rfl
@[simp, grind =] lemma outDim_counterexampleReLUANN :
    counterexampleReLUANN.outDim = 1 := by rfl

lemma hasPosDims_counterexampleReLUANN : counterexampleReLUANN.HasPosDims := by
  rw [counterexampleReLUANN_def, NeuralNetwork.ANN.hasPosDims_mk,
    NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
  norm_num

private lemma realizeAt_congr_mk {m : ℕ} (Φ : NeuralNetwork.ANN) (c : NeuralNetwork.ANNChain m 1)
    (hΦ : Φ = NeuralNetwork.ANN.mk m 1 c) (act : ℝ → ℝ)
    (hin : Φ.inDim = m) (hout : Φ.outDim = 1) (x : Fin m → ℝ) :
    Φ.realizeAt act hin hout x 0 = c.realize act x 0 := by
  subst hΦ; rw [NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.realize_mk]; rfl

lemma vofmlRawFluxANN_counterexampleReLUANN {I : Type*} [AddCommGroup I] [One I]
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) :
    vofmlRawFluxANN 1 counterexampleReLUANN inDim_counterexampleReLUANN
      outDim_counterexampleReLUANN NeuralNetwork.relu dir positive β α i j k =
      NeuralNetwork.relu (2 - 4 * α i j k) := by
  rw [vofmlRawFluxANN_def, vofmlRawFlux_def, evalFluxANN_def,
    realizeAt_congr_mk counterexampleReLUANN _ counterexampleReLUANN_def]
  simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    NeuralNetwork.multidimAct_apply, Matrix.of_apply, one_mul, add_zero]
  congr 1
  rw [Finset.sum_eq_single centerStencilIdx1]
  · simp only [↓reduceIte, centerStencilIdx1_def, vofmlNetworkInput_castSucc,
      flattenStencil_stencilFin3Equiv]
    have hc : extractDirectionalStencil 1 dir positive α i j k 1 1 1 = α i j k :=
      extractDirectionalStencil_center 1 dir positive α i j k
    rw [hc]; ring
  · intro b _ hb; simp [hb]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Counterexample on `ZMod 3 × ZMod 3 × ZMod 3` witnessing that bounding only initial data
`α ∈ [0, 1]`, post-`x`-sweep data `α^x ∈ [0, 1]`, and the `x`-face fluxes (with constant positive
velocity and CFL `0 < βx, βy, βz ≤ 1`) does not imply `0 ≤ splitStep3D ... ≤ 1` when `fluxY` and
`fluxZ` are computed by an unprojected ReLU neural network predictor. -/
theorem exists_counterexample_literal_lemma_final_bounds :
    ∃ (dx dt ux uy uz : ℝ) (α fluxX fluxY fluxZ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ)
      (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = (2 * 1 + 1) ^ 3 + 1) (hout : Φ.outDim = 1),
      0 < dx ∧ 0 < dt ∧ 0 < ux ∧ 0 < uy ∧ 0 < uz ∧
      0 < ux * dt / dx ∧ ux * dt / dx ≤ 1 ∧ 0 < uy * dt / dx ∧ uy * dt / dx ≤ 1 ∧
      0 < uz * dt / dx ∧ uz * dt / dx ≤ 1 ∧ Φ.HasPosDims ∧
      (∃ p q : ZMod 3 × ZMod 3 × ZMod 3, α p.1 p.2.1 p.2.2 ≠ α q.1 q.2.1 q.2.2) ∧
      (∀ i j k, α i j k ∈ Set.Icc 0 1) ∧
      (∀ i j k, sweepX (ux * dt / dx) α fluxX i j k ∈ Set.Icc 0 1) ∧
      (∀ i j k,
        (0 ≤ fluxX i j k ∧
          fluxX i j k ≤ (1 / (ux * dt / dx)) * sweepX (ux * dt / dx) α fluxX i j k) ∧
        (0 ≤ 1 - fluxX i j k ∧
          1 - fluxX i j k ≤ (1 / (ux * dt / dx)) * (1 - sweepX (ux * dt / dx) α fluxX i j k))) ∧
      fluxY = vofmlRawFluxANN 1 Φ hin hout NeuralNetwork.relu 1 true (uy * dt / dx)
        (sweepX (ux * dt / dx) α fluxX) ∧
      fluxZ = vofmlRawFluxANN 1 Φ hin hout NeuralNetwork.relu 2 true (uz * dt / dx)
        (sweepY (uy * dt / dx) (sweepX (ux * dt / dx) α fluxX) fluxY) ∧
      splitStep3D (ux * dt / dx) (uy * dt / dx) (uz * dt / dx) α fluxX fluxY fluxZ 0 0 0 < 0 := by
  let α : ZMod 3 → ZMod 3 → ZMod 3 → ℝ := fun _ j _ ↦ if j = 0 then (1 / 4 : ℝ) else 3 / 4
  let fluxX : ZMod 3 → ZMod 3 → ZMod 3 → ℝ := α
  let fluxY := vofmlRawFluxANN 1 counterexampleReLUANN inDim_counterexampleReLUANN
    outDim_counterexampleReLUANN NeuralNetwork.relu 1 true (1 / 2 : ℝ) (sweepX (1 / 2 : ℝ) α fluxX)
  let fluxZ := vofmlRawFluxANN 1 counterexampleReLUANN inDim_counterexampleReLUANN
    outDim_counterexampleReLUANN NeuralNetwork.relu 2 true (1 / 2 : ℝ)
    (sweepY (1 / 2 : ℝ) (sweepX (1 / 2 : ℝ) α fluxX) fluxY)
  have hβ : (1 : ℝ) * (1 / 2 : ℝ) / 1 = 1 / 2 := by norm_num
  have hsx : ∀ i j k : ZMod 3, sweepX (1 / 2 : ℝ) α fluxX i j k = α i j k := fun i j k ↦ by
    simp only [sweepX_apply, fluxX, α, sub_self, mul_zero, sub_zero]
  have hfy : ∀ i j k : ZMod 3, fluxY i j k = if j = 0 then (1 : ℝ) else 0 := fun i j k ↦ by
    rw [show fluxY i j k = NeuralNetwork.relu (2 - 4 * sweepX (1 / 2 : ℝ) α fluxX i j k) from
      vofmlRawFluxANN_counterexampleReLUANN 1 true (1 / 2) _ i j k, hsx]
    by_cases hj : j = 0
    · simp only [α, ite_eq_left hj]
      rw [show (2 - 4 * (1 / 4 : ℝ)) = 1 by norm_num,
        NeuralNetwork.relu_eq_self_of_nonneg zero_le_one]
    · simp only [α, ite_eq_right hj]
      rw [show (2 - 4 * (3 / 4 : ℝ)) = -1 by norm_num,
        NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)]
  have hsy : ∀ i j k : ZMod 3, sweepY (1 / 2 : ℝ) (sweepX (1 / 2 : ℝ) α fluxX) fluxY i j k =
      if j = 0 then (-1 / 4 : ℝ) else if j = 1 then (5 / 4 : ℝ) else (3 / 4 : ℝ) := by
    intro i j k; rw [sweepY_apply, hsx, hfy, hfy]
    have hj : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    rcases hj j with rfl | rfl | rfl
    · rw [show (0 : ZMod 3) - 1 = 2 by decide]; simp [α, h20]; norm_num
    · rw [show (1 : ZMod 3) - 1 = 0 by decide]; simp [α]; norm_num
    · rw [show (2 : ZMod 3) - 1 = 1 by decide]; simp [α, h20, h21]
  have hfz : ∀ i j k : ZMod 3, fluxZ i j k = fluxZ i j (k - 1) := fun i j k ↦ by
    have h1 := vofmlRawFluxANN_counterexampleReLUANN (I := ZMod 3) 2 true (1 / 2)
      (sweepY (1 / 2) (sweepX (1 / 2) α fluxX) fluxY) i j k
    have h2 := vofmlRawFluxANN_counterexampleReLUANN (I := ZMod 3) 2 true (1 / 2)
      (sweepY (1 / 2) (sweepX (1 / 2) α fluxX) fluxY) i j (k - 1)
    change vofmlRawFluxANN 1 counterexampleReLUANN inDim_counterexampleReLUANN
        outDim_counterexampleReLUANN NeuralNetwork.relu 2 true (1 / 2) _ i j k =
      vofmlRawFluxANN 1 counterexampleReLUANN inDim_counterexampleReLUANN
        outDim_counterexampleReLUANN NeuralNetwork.relu 2 true (1 / 2) _ i j (k - 1)
    rw [h1, h2, hsy, hsy]
  refine ⟨1, 1 / 2, 1, 1, 1, α, fluxX, fluxY, fluxZ, counterexampleReLUANN,
    inDim_counterexampleReLUANN, outDim_counterexampleReLUANN,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hasPosDims_counterexampleReLUANN,
    ⟨(0, 0, 0), (0, 1, 0), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp [α, h10]; norm_num
  · intro i j k; by_cases hj : j = 0 <;> [simp [α, hj]; simp [α, hj]] <;> norm_num
  · intro i j k; rw [hβ, hsx]; by_cases hj : j = 0 <;> [simp [α, hj]; simp [α, hj]] <;> norm_num
  · intro i j k; rw [hβ, hsx]; by_cases hj : j = 0 <;> simp [fluxX, α, hj] <;> norm_num
  · simp only [hβ]; rfl
  · simp only [hβ]; rfl
  · rw [hβ, splitStep3D_apply, sweepZ_apply, hfz, sub_self, mul_zero, sub_zero, hsy]; norm_num

/-- Counterexample on `ZMod 3 × ZMod 3 × ZMod 3` witnessing that under the printed post-update
superscript `α^x` in `M^x = min(1, (1 / βx) * α^x)`, the upwind choice `fluxX = α` violates the
upper admissibility bound even though `0 ≤ α ≤ 1`, `0 < βx ≤ 1`, and `0 ≤ α^x ≤ 1`. -/
theorem exists_counterexample_postupdate_upwind_admissibility :
    ∃ (dx dt ux : ℝ) (α fluxX : ZMod 3 → ZMod 3 → ZMod 3 → ℝ),
      0 < dx ∧ 0 < dt ∧ 0 < ux ∧ 0 < ux * dt / dx ∧ ux * dt / dx ≤ 1 ∧
      (∀ i j k, α i j k ∈ Set.Icc 0 1) ∧ fluxX = α ∧
      (∀ i j k, sweepX (ux * dt / dx) α fluxX i j k ∈ Set.Icc 0 1) ∧
      min 1 ((1 / (ux * dt / dx)) * sweepX (ux * dt / dx) α fluxX 0 0 0) < fluxX 0 0 0 := by
  let α : ZMod 3 → ZMod 3 → ZMod 3 → ℝ :=
    fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then (1 / 2 : ℝ) else 0
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  refine ⟨1, 3 / 4, 1, α, α, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, rfl, ?_, ?_⟩
  · intro i j k; by_cases h : i = 0 ∧ j = 0 ∧ k = 0 <;> simp [α, h]; norm_num
  · intro i j k
    rw [show (1 : ℝ) * (3 / 4 : ℝ) / 1 = 3 / 4 by norm_num, sweepX_apply]
    by_cases hjk : j = 0 ∧ k = 0
    · have hi : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hi i with rfl | rfl | rfl
      · rw [show (0 : ZMod 3) - 1 = 2 by decide]; simp [α, hjk, h20]; norm_num
      · rw [show (1 : ZMod 3) - 1 = 0 by decide]; simp [α, hjk]; norm_num
      · rw [show (2 : ZMod 3) - 1 = 1 by decide]; simp [α, hjk, h20]
    · simp [α, hjk]
  · rw [show (1 : ℝ) * (3 / 4 : ℝ) / 1 = 3 / 4 by norm_num, sweepX_apply,
      show (0 : ZMod 3) - 1 = 2 by decide]
    simp [α, h20]; norm_num

end Counterexamples

/-! ### 3. Projected and Final Symmetrized VOF-ML Flux (Definition 3.5) -/

section ProjectedVOFML
variable {I : Type*} [AddCommGroup I] [One I]

/-- Projected directional VOF-ML flux clamping `vofmlRawFlux` onto the pre-update admissibility
interval `[fluxLowerBound β (α i j k), fluxUpperBound β (α i j k)]`. -/
noncomputable def vofmlProjectedFlux (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) : ℝ :=
  clampIcc (fluxLowerBound β (α i j k)) (fluxUpperBound β (α i j k))
    (vofmlRawFlux m net dir positive β α i j k)

lemma vofmlProjectedFlux_def (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) :
    vofmlProjectedFlux m net dir positive β α i j k =
      clampIcc (fluxLowerBound β (α i j k)) (fluxUpperBound β (α i j k))
        (vofmlRawFlux m net dir positive β α i j k) := by rfl

/-- `vofmlProjectedFlux` equals the canonical `Mathlib` interval projection `Set.projIcc`. -/
theorem vofmlProjectedFlux_eq_projIcc (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k ∈ Set.Icc 0 1) :
    vofmlProjectedFlux m net dir positive β α i j k =
      (Set.projIcc (fluxLowerBound β (α i j k)) (fluxUpperBound β (α i j k))
        (fluxLowerBound_le_fluxUpperBound hβ0 hβ1 hα.1 hα.2)
        (vofmlRawFlux m net dir positive β α i j k) : ℝ) :=
  clampIcc_eq_coe_projIcc (fluxLowerBound_le_fluxUpperBound hβ0 hβ1 hα.1 hα.2) _

/-- Projected directional VOF-ML flux evaluated on a concrete `NeuralNetwork.ANN`. -/
noncomputable def vofmlProjectedFluxANN (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) : ℝ :=
  vofmlProjectedFlux m (evalFluxANN m Φ hin hout act) dir positive β α i j k

lemma vofmlProjectedFluxANN_def (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) :
    vofmlProjectedFluxANN m Φ hin hout act dir positive β α i j k =
      vofmlProjectedFlux m (evalFluxANN m Φ hin hout act) dir positive β α i j k := by rfl

/-- Under `0 ≤ β ≤ 1` and `α i j k ∈ [0, 1]`, `vofmlProjectedFlux` lies in
`[fluxLowerBound β (α i j k), fluxUpperBound β (α i j k)]`. -/
theorem vofmlProjectedFlux_mem_fluxBounds (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k ∈ Set.Icc 0 1) :
    vofmlProjectedFlux m net dir positive β α i j k ∈
      Set.Icc (fluxLowerBound β (α i j k)) (fluxUpperBound β (α i j k)) :=
  clampIcc_mem_Icc (fluxLowerBound_le_fluxUpperBound hβ0 hβ1 hα.1 hα.2) _

/-- On an empty cell (`α i j k = 0`) with `0 < β ≤ 1`, `vofmlProjectedFlux` evaluates to `0`. -/
theorem vofmlProjectedFlux_of_eq_zero (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k = 0) :
    vofmlProjectedFlux m net dir positive β α i j k = 0 := by
  rw [vofmlProjectedFlux_def, hα, fluxLowerBound_zero_eq_zero hβ.le hβ1,
    fluxUpperBound_zero_eq_zero hβ, clampIcc_self]

/-- On a full cell (`α i j k = 1`) with `0 < β ≤ 1`, `vofmlProjectedFlux` evaluates to `1`. -/
theorem vofmlProjectedFlux_of_eq_one (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k = 1) :
    vofmlProjectedFlux m net dir positive β α i j k = 1 := by
  rw [vofmlProjectedFlux_def, hα, fluxLowerBound_one_eq_one hβ,
    fluxUpperBound_one_eq_one hβ.le hβ1, clampIcc_self]

/-- Projection preserves fluid-switch additivity: whenever `net` satisfies
`net (1 - s) β = 1 - net s β`, `0 ≤ β ≤ 1`, and `α i j k ∈ [0, 1]`, the projected flux satisfies
`vofmlProjectedFlux ... (complementField α) + vofmlProjectedFlux ... α = 1`. -/
theorem vofmlProjectedFlux_add_complement (m : ℕ) {net : Stencil3D (2 * m + 1) → ℝ → ℝ}
    (hadd : ∀ s γ, net (fun a b c ↦ 1 - s a b c) γ = 1 - net s γ)
    (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k ∈ Set.Icc 0 1) :
    vofmlProjectedFlux m net dir positive β α i j k +
      vofmlProjectedFlux m net dir positive β (complementField α) i j k = 1 := by
  rw [vofmlProjectedFlux_def, vofmlProjectedFlux_def, complementField_apply,
    fluxLowerBound_one_sub, fluxUpperBound_one_sub, vofmlRawFlux_def, vofmlRawFlux_def,
    extractDirectionalStencil_complementField, hadd,
    clampIcc_one_sub (fluxLowerBound_le_fluxUpperBound hβ0 hβ1 hα.1 hα.2)]
  ring

/-- Complete Definition 3.5 (`\label{eq:fflux}`) VOF-ML flux: projects `combinedSymmFlux rawNet`
onto the admissibility interval `[m^x_{i,j,k}, M^x_{i,j,k}]`. -/
noncomputable def vofmlFinalFlux (m : ℕ) (rawNet : (Fin ((2 * m + 1) ^ 3) → ℝ) → ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) : ℝ :=
  vofmlProjectedFlux m (fun s γ ↦ combinedSymmFlux rawNet (flattenStencil m s) γ)
    dir positive β α i j k

lemma vofmlFinalFlux_def (m : ℕ) (rawNet : (Fin ((2 * m + 1) ^ 3) → ℝ) → ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) :
    vofmlFinalFlux m rawNet dir positive β α i j k =
      vofmlProjectedFlux m (fun s γ ↦ combinedSymmFlux rawNet (flattenStencil m s) γ)
        dir positive β α i j k := by rfl

/-- Complete Definition 3.5 (`\label{eq:fflux}`) VOF-ML flux evaluated by the concrete
equal-depth symmetry- and additivity-enforcing network `combinedSymmANN Φ hin hout`. -/
noncomputable def vofmlFinalFluxANN (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) : ℝ :=
  vofmlProjectedFluxANN m (combinedSymmANN Φ hin hout)
    (inDim_combinedSymmANN Φ hin hout) (outDim_combinedSymmANN Φ hin hout)
    act dir positive β α i j k

lemma vofmlFinalFluxANN_def (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) :
    vofmlFinalFluxANN m Φ hin hout act dir positive β α i j k =
      vofmlProjectedFluxANN m (combinedSymmANN Φ hin hout)
        (inDim_combinedSymmANN Φ hin hout) (outDim_combinedSymmANN Φ hin hout)
        act dir positive β α i j k := by rfl

/-- End-to-end architectural equivalence: `vofmlFinalFluxANN` coincides pointwise with
`vofmlFinalFlux` applied to `Φ`'s scalar realization under every activation `act`. -/
theorem vofmlFinalFluxANN_eq_vofmlFinalFlux (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) :
    vofmlFinalFluxANN m Φ hin hout act dir positive β α i j k =
      vofmlFinalFlux m (fun x γ ↦ Φ.realizeAt act hin hout (Fin.snoc x γ) 0)
        dir positive β α i j k := by
  rw [vofmlFinalFluxANN_def, vofmlProjectedFluxANN_def, vofmlProjectedFlux_def,
    vofmlFinalFlux_def, vofmlProjectedFlux_def, vofmlRawFlux_def, vofmlRawFlux_def,
    evalFluxANN_def, vofmlNetworkInput_def, realizeAt_combinedSymmANN]

/-- `vofmlFinalFlux` unconditionally lies inside `[fluxLowerBound β (α i j k),
fluxUpperBound β (α i j k)]` whenever `0 ≤ β ≤ 1` and `α i j k ∈ [0, 1]`. -/
theorem vofmlFinalFlux_mem_fluxBounds (m : ℕ)
    (rawNet : (Fin ((2 * m + 1) ^ 3) → ℝ) → ℝ → ℝ) (dir : Fin 3) (positive : Bool)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {α : I → I → I → ℝ} {i j k : I}
    (hα : α i j k ∈ Set.Icc 0 1) :
    vofmlFinalFlux m rawNet dir positive β α i j k ∈
      Set.Icc (fluxLowerBound β (α i j k)) (fluxUpperBound β (α i j k)) :=
  vofmlProjectedFlux_mem_fluxBounds m _ dir positive hβ0 hβ1 hα

/-- `vofmlFinalFluxANN` unconditionally lies inside `[fluxLowerBound β (α i j k),
fluxUpperBound β (α i j k)]` whenever `0 ≤ β ≤ 1` and `α i j k ∈ [0, 1]`. -/
theorem vofmlFinalFluxANN_mem_fluxBounds (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k ∈ Set.Icc 0 1) :
    vofmlFinalFluxANN m Φ hin hout act dir positive β α i j k ∈
      Set.Icc (fluxLowerBound β (α i j k)) (fluxUpperBound β (α i j k)) :=
  vofmlProjectedFlux_mem_fluxBounds m _ dir positive hβ0 hβ1 hα

/-- Exact fluid-switch additivity of the final projected VOF-ML flux `vofmlFinalFlux`. -/
theorem vofmlFinalFlux_add_complement (m : ℕ)
    (rawNet : (Fin ((2 * m + 1) ^ 3) → ℝ) → ℝ → ℝ) (dir : Fin 3) (positive : Bool)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {α : I → I → I → ℝ} {i j k : I}
    (hα : α i j k ∈ Set.Icc 0 1) :
    vofmlFinalFlux m rawNet dir positive β α i j k +
      vofmlFinalFlux m rawNet dir positive β (complementField α) i j k = 1 := by
  refine vofmlProjectedFlux_add_complement m ?_ dir positive hβ0 hβ1 hα
  intro s γ
  have hfl : flattenStencil m (fun a b c ↦ 1 - s a b c) = fluidSwitch (flattenStencil m s) := by
    rw [flattenStencil_one_sub, fluidSwitch_def]
  rw [hfl]
  linarith [combinedSymmFlux_add_fluidSwitch rawNet (flattenStencil m s) γ]

/-- Exact fluid-switch additivity of the concrete neural-network VOF-ML flux `vofmlFinalFluxANN`. -/
theorem vofmlFinalFluxANN_add_complement (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k ∈ Set.Icc 0 1) :
    vofmlFinalFluxANN m Φ hin hout act dir positive β α i j k +
      vofmlFinalFluxANN m Φ hin hout act dir positive β (complementField α) i j k = 1 := by
  rw [vofmlFinalFluxANN_eq_vofmlFinalFlux, vofmlFinalFluxANN_eq_vofmlFinalFlux]
  exact vofmlFinalFlux_add_complement m _ dir positive hβ0 hβ1 hα

/-! ### 4. Full 3-Sweep VOF-ML Scheme, Conservation, Fluid-Switch Equivariance, and Witness -/

/-- Full 3-sweep projected VOF-ML operator computing `α^x`, `α^y`, and `\overline{α}`. -/
noncomputable def vofmlSplitStep3D (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (βx βy βz : ℝ) (α : I → I → I → ℝ) : I → I → I → ℝ :=
  let αx := sweepX βx α (vofmlProjectedFlux m net 0 true βx α)
  let αy := sweepY βy αx (vofmlProjectedFlux m net 1 true βy αx)
  sweepZ βz αy (vofmlProjectedFlux m net 2 true βz αy)

lemma vofmlSplitStep3D_def (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (βx βy βz : ℝ) (α : I → I → I → ℝ) :
    vofmlSplitStep3D m net βx βy βz α =
      let αx := sweepX βx α (vofmlProjectedFlux m net 0 true βx α)
      let αy := sweepY βy αx (vofmlProjectedFlux m net 1 true βy αx)
      sweepZ βz αy (vofmlProjectedFlux m net 2 true βz αy) := by rfl

/-- Signed-velocity 3-sweep projected VOF-ML operator with upwind stencil reversal. -/
noncomputable def vofmlSplitStep3DSigned (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (cx cy cz : ℝ) (α : I → I → I → ℝ) : I → I → I → ℝ :=
  let αx := sweepXSigned cx α (vofmlProjectedFlux m net 0 true |cx| α)
    (vofmlProjectedFlux m net 0 false |cx| α)
  let αy := sweepYSigned cy αx (vofmlProjectedFlux m net 1 true |cy| αx)
    (vofmlProjectedFlux m net 1 false |cy| αx)
  sweepZSigned cz αy (vofmlProjectedFlux m net 2 true |cz| αy)
    (vofmlProjectedFlux m net 2 false |cz| αy)

lemma vofmlSplitStep3DSigned_def (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (cx cy cz : ℝ) (α : I → I → I → ℝ) :
    vofmlSplitStep3DSigned m net cx cy cz α =
      let αx := sweepXSigned cx α (vofmlProjectedFlux m net 0 true |cx| α)
        (vofmlProjectedFlux m net 0 false |cx| α)
      let αy := sweepYSigned cy αx (vofmlProjectedFlux m net 1 true |cy| αx)
        (vofmlProjectedFlux m net 1 false |cy| αx)
      sweepZSigned cz αy (vofmlProjectedFlux m net 2 true |cz| αy)
        (vofmlProjectedFlux m net 2 false |cz| αy) := by rfl

/-- All three directional sweeps of `vofmlSplitStep3D` preserve `[0, 1]` unconditionally under
`0 ≤ βx, βy, βz ≤ 1` for any raw flux predictor `net`. -/
theorem vofmlSplitStep3D_sweeps_mem_Icc (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) :
    let αx := sweepX βx α (vofmlProjectedFlux m net 0 true βx α)
    let αy := sweepY βy αx (vofmlProjectedFlux m net 1 true βy αx)
    (∀ i j k, αx i j k ∈ Set.Icc 0 1) ∧ (∀ i j k, αy i j k ∈ Set.Icc 0 1) ∧
      (∀ i j k, vofmlSplitStep3D m net βx βy βz α i j k ∈ Set.Icc 0 1) := by
  have hx := sweepX_mem_Icc hx0 hα fun i j k ↦
    vofmlProjectedFlux_mem_fluxBounds m net 0 true hx0 hx1 (hα i j k)
  have hy := sweepY_mem_Icc hy0 hx fun i j k ↦
    vofmlProjectedFlux_mem_fluxBounds m net 1 true hy0 hy1 (hx i j k)
  have hz := sweepZ_mem_Icc hz0 hy fun i j k ↦
    vofmlProjectedFlux_mem_fluxBounds m net 2 true hz0 hz1 (hy i j k)
  exact ⟨hx, hy, hz⟩

/-- Full 3D VOF-ML discrete maximum principle: under `0 ≤ βx, βy, βz ≤ 1`, `vofmlSplitStep3D`
preserves `[0, 1]` for any raw flux predictor `net`. -/
theorem vofmlSplitStep3D_mem_Icc (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (i j k : I) :
    vofmlSplitStep3D m net βx βy βz α i j k ∈ Set.Icc 0 1 :=
  (vofmlSplitStep3D_sweeps_mem_Icc m net hx0 hx1 hy0 hy1 hz0 hz1 hα).2.2 i j k

/-- Multi-step `[0, 1]` preservation across any `n : ℕ` time steps of `vofmlSplitStep3D`. -/
theorem iterate_vofmlSplitStep3D_mem_Icc (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (n : ℕ) (i j k : I) :
    ((vofmlSplitStep3D m net βx βy βz)^[n] α) i j k ∈ Set.Icc 0 1 := by
  induction n generalizing α i j k with
  | zero => simpa using hα i j k
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact vofmlSplitStep3D_mem_Icc m net hx0 hx1 hy0 hy1 hz0 hz1 (fun a b c ↦ ih hα a b c) i j k

/-- Discrete maximum principle for `vofmlSplitStep3D` driven by a concrete `NeuralNetwork.ANN`. -/
theorem vofmlSplitStep3D_ann_mem_Icc (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (i j k : I) :
    vofmlSplitStep3D m (evalFluxANN m Φ hin hout act) βx βy βz α i j k ∈ Set.Icc 0 1 :=
  vofmlSplitStep3D_mem_Icc m _ hx0 hx1 hy0 hy1 hz0 hz1 hα i j k

/-- Discrete maximum principle for the full symmetrized+additive+projected VOF-ML network
`combinedSymmANN Φ hin hout`. -/
theorem vofmlSplitStep3D_finalANN_mem_Icc (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (i j k : I) :
    vofmlSplitStep3D m
      (evalFluxANN m (combinedSymmANN Φ hin hout)
        (inDim_combinedSymmANN Φ hin hout) (outDim_combinedSymmANN Φ hin hout) act)
      βx βy βz α i j k ∈ Set.Icc 0 1 :=
  vofmlSplitStep3D_ann_mem_Icc m (combinedSymmANN Φ hin hout) _ _ act hx0 hx1 hy0 hy1 hz0 hz1
    hα i j k

/-- Discrete maximum principle for `vofmlSplitStep3DSigned` under `|cx|, |cy|, |cz| ≤ 1`. -/
theorem vofmlSplitStep3DSigned_mem_Icc (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    {cx cy cz : ℝ} (hx : |cx| ≤ 1) (hy : |cy| ≤ 1) (hz : |cz| ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (i j k : I) :
    vofmlSplitStep3DSigned m net cx cy cz α i j k ∈ Set.Icc 0 1 := by
  have hax := sweepXSigned_mem_Icc cx hα
    (fun a b c ↦ vofmlProjectedFlux_mem_fluxBounds m net 0 true (abs_nonneg cx) hx (hα a b c))
    (fun a b c ↦ vofmlProjectedFlux_mem_fluxBounds m net 0 false (abs_nonneg cx) hx (hα a b c))
  have hay := sweepYSigned_mem_Icc cy hax
    (fun a b c ↦ vofmlProjectedFlux_mem_fluxBounds m net 1 true (abs_nonneg cy) hy (hax a b c))
    (fun a b c ↦ vofmlProjectedFlux_mem_fluxBounds m net 1 false (abs_nonneg cy) hy (hax a b c))
  exact sweepZSigned_mem_Icc cz hay
    (fun a b c ↦ vofmlProjectedFlux_mem_fluxBounds m net 2 true (abs_nonneg cz) hz (hay a b c))
    (fun a b c ↦ vofmlProjectedFlux_mem_fluxBounds m net 2 false (abs_nonneg cz) hz (hay a b c))
    i j k

/-- Exact discrete volume conservation for `vofmlSplitStep3D` on any finite periodic grid. -/
theorem sum_vofmlSplitStep3D [Fintype I] (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (βx βy βz : ℝ) (α : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, vofmlSplitStep3D m net βx βy βz α i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  rw [vofmlSplitStep3D_def]; dsimp only; rw [sum_sweepZ, sum_sweepY, sum_sweepX]

/-- Exact discrete volume conservation across `n : ℕ` iterations of `vofmlSplitStep3D`. -/
theorem sum_iterate_vofmlSplitStep3D [Fintype I] (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (βx βy βz : ℝ) (α : I → I → I → ℝ) (n : ℕ) :
    ∑ i : I, ∑ j : I, ∑ k : I, ((vofmlSplitStep3D m net βx βy βz)^[n] α) i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', sum_vofmlSplitStep3D, ih]

/-- Exact discrete volume conservation for `vofmlSplitStep3DSigned` on any finite periodic grid. -/
theorem sum_vofmlSplitStep3DSigned [Fintype I] (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (cx cy cz : ℝ) (α : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, vofmlSplitStep3DSigned m net cx cy cz α i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  rw [vofmlSplitStep3DSigned_def]; dsimp only
  rw [sum_sweepZSigned, sum_sweepYSigned, sum_sweepXSigned]

/-- Full 3-sweep fluid-interchange equivariance for `vofmlSplitStep3D` driven by `combinedSymmFlux`:
exchanging fluid A and fluid B commutes with the full 3D projected VOF-ML time step. -/
theorem complementField_vofmlSplitStep3D_final (m : ℕ)
    (rawNet : (Fin ((2 * m + 1) ^ 3) → ℝ) → ℝ → ℝ)
    {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) :
    let net := fun s γ ↦ combinedSymmFlux rawNet (flattenStencil m s) γ
    complementField (vofmlSplitStep3D m net βx βy βz α) =
      vofmlSplitStep3D m net βx βy βz (complementField α) := by
  intro net
  have ⟨hx, hy, _⟩ := vofmlSplitStep3D_sweeps_mem_Icc m net hx0 hx1 hy0 hy1 hz0 hz1 hα
  have hcx : complementField (sweepX βx α (vofmlProjectedFlux m net 0 true βx α)) =
      sweepX βx (complementField α) (vofmlProjectedFlux m net 0 true βx (complementField α)) := by
    refine complementField_sweepX βx α _ _ fun i j k ↦ ?_
    have hadd := vofmlFinalFlux_add_complement m rawNet 0 true hx0 hx1 (hα i j k)
    rw [vofmlFinalFlux_def, vofmlFinalFlux_def] at hadd; linarith
  have hcy : complementField
        (sweepY βy (sweepX βx α (vofmlProjectedFlux m net 0 true βx α))
          (vofmlProjectedFlux m net 1 true βy
            (sweepX βx α (vofmlProjectedFlux m net 0 true βx α)))) =
      sweepY βy (sweepX βx (complementField α)
          (vofmlProjectedFlux m net 0 true βx (complementField α)))
        (vofmlProjectedFlux m net 1 true βy
          (sweepX βx (complementField α)
            (vofmlProjectedFlux m net 0 true βx (complementField α)))) := by
    rw [← hcx]
    refine complementField_sweepY βy _ _ _ fun i j k ↦ ?_
    have hadd := vofmlFinalFlux_add_complement m rawNet 1 true hy0 hy1 (hx i j k)
    rw [vofmlFinalFlux_def, vofmlFinalFlux_def] at hadd; linarith
  rw [vofmlSplitStep3D_def, vofmlSplitStep3D_def]; dsimp only; rw [← hcy]
  refine complementField_sweepZ βz _ _ _ fun i j k ↦ ?_
  have hadd := vofmlFinalFlux_add_complement m rawNet 2 true hz0 hz1 (hy i j k)
  rw [vofmlFinalFlux_def, vofmlFinalFlux_def] at hadd; linarith

/-- Full 3-sweep fluid-interchange equivariance for `vofmlSplitStep3D` driven by the concrete
equal-depth neural network `combinedSymmANN Φ hin hout`. -/
theorem complementField_vofmlSplitStep3D_finalANN (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) :
    let net := evalFluxANN m (combinedSymmANN Φ hin hout)
      (inDim_combinedSymmANN Φ hin hout) (outDim_combinedSymmANN Φ hin hout) act
    complementField (vofmlSplitStep3D m net βx βy βz α) =
      vofmlSplitStep3D m net βx βy βz (complementField α) := by
  have heq : evalFluxANN m (combinedSymmANN Φ hin hout)
        (inDim_combinedSymmANN Φ hin hout) (outDim_combinedSymmANN Φ hin hout) act =
      fun s γ ↦ combinedSymmFlux (fun x t ↦ Φ.realizeAt act hin hout (Fin.snoc x t) 0)
        (flattenStencil m s) γ := by
    funext s γ
    rw [evalFluxANN_def, vofmlNetworkInput_def, realizeAt_combinedSymmANN]
  dsimp only; rw [heq]
  exact complementField_vofmlSplitStep3D_final m _ hx0 hx1 hy0 hy1 hz0 hz1 hα

/-- Concrete intended-domain witness on `ZMod 4 × ZMod 4 × ZMod 4` with mixed volume fractions
`{0, 1/4, 3/4, 1}`, Courant numbers `(1/10, 1/5, 3/10)` matching Test 1, and the five-layer
symmetrized ReLU VOF-ML network `sampleCombinedVofmlANN` satisfying `HasPosDims`, depth `5`,
`[0, 1]` preservation, exact volume conservation, and fluid-interchange equivariance. -/
theorem test1Grid4_vofmlSplitStep3D_witness :
    ∃ (α : ZMod 4 → ZMod 4 → ZMod 4 → ℝ),
      sampleCombinedVofmlANN.length = 5 ∧ sampleCombinedVofmlANN.HasPosDims ∧
      (∀ i j k, α i j k ∈ Set.Icc 0 1) ∧
      (∃ i₀ j₀ k₀, α i₀ j₀ k₀ = 1 / 4) ∧ (∃ i₁ j₁ k₁, α i₁ j₁ k₁ = 3 / 4) ∧
      (let net := evalFluxANN 1 sampleCombinedVofmlANN inDim_sampleCombinedVofmlANN
        outDim_sampleCombinedVofmlANN NeuralNetwork.relu
      (∀ i j k, vofmlSplitStep3D 1 net (1 / 10) (1 / 5) (3 / 10) α i j k ∈ Set.Icc 0 1) ∧
      (∑ i : ZMod 4, ∑ j : ZMod 4, ∑ k : ZMod 4,
          vofmlSplitStep3D 1 net (1 / 10) (1 / 5) (3 / 10) α i j k =
        ∑ i : ZMod 4, ∑ j : ZMod 4, ∑ k : ZMod 4, α i j k) ∧
      complementField (vofmlSplitStep3D 1 net (1 / 10) (1 / 5) (3 / 10) α) =
        vofmlSplitStep3D 1 net (1 / 10) (1 / 5) (3 / 10) (complementField α)) := by
  let α : ZMod 4 → ZMod 4 → ZMod 4 → ℝ := fun i j k ↦
    if i = 0 ∧ j = 0 ∧ k = 0 then (1 : ℝ)
    else if i = 1 ∧ j = 0 ∧ k = 0 then 3 / 4
    else if i = 2 ∧ j = 0 ∧ k = 0 then 1 / 4 else 0
  have hα : ∀ i j k, α i j k ∈ Set.Icc 0 1 := by
    intro i j k
    by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
    · simp [α, h0]
    · by_cases h1 : i = 1 ∧ j = 0 ∧ k = 0
      · simp only [α, ite_eq_right h0, ite_eq_left h1]; norm_num
      · by_cases h2 : i = 2 ∧ j = 0 ∧ k = 0
        · simp only [α, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; norm_num
        · simp [α, h0, h1, h2]
  refine ⟨α, length_sampleCombinedVofmlANN, hasPosDims_sampleCombinedVofmlANN,
    hα, ⟨2, 0, 0, ?_⟩, ⟨1, 0, 0, ?_⟩, ?_, ?_, ?_⟩
  · have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    simp [α, h20, h21]
  · have h10 : (1 : ZMod 4) ≠ 0 := by decide
    simp [α, h10]
  · exact vofmlSplitStep3D_ann_mem_Icc 1 sampleCombinedVofmlANN inDim_sampleCombinedVofmlANN
      outDim_sampleCombinedVofmlANN NeuralNetwork.relu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hα
  · exact sum_vofmlSplitStep3D 1 _ (1 / 10) (1 / 5) (3 / 10) α
  · have hnet : evalFluxANN 1 sampleCombinedVofmlANN inDim_sampleCombinedVofmlANN
        outDim_sampleCombinedVofmlANN NeuralNetwork.relu =
      evalFluxANN 1 (combinedSymmANN (n := 3) sampleVofmlANN inDim_sampleVofmlANN
        outDim_sampleVofmlANN) (inDim_combinedSymmANN _ _ _)
        (outDim_combinedSymmANN _ _ _) NeuralNetwork.relu := by
      funext s γ
      rw [evalFluxANN_def, evalFluxANN_def, vofmlNetworkInput_def,
        realizeAt_sampleCombinedVofmlANN_relu, realizeAt_combinedSymmANN_relu]
    rw [hnet]
    exact complementField_vofmlSplitStep3D_finalANN 1 sampleVofmlANN inDim_sampleVofmlANN
      outDim_sampleVofmlANN NeuralNetwork.relu (βx := 1 / 10) (βy := 1 / 5) (βz := 3 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα

end ProjectedVOFML

end Papers.arxiv_2507_05218
