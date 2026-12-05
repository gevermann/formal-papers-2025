module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinh Nguyen, Keith Promislow, Brian Wetton,
   "Quasisteady patterns in interfaces: Folding and Faceting", arXiv:2501.15342v1,
   https://arxiv.org/abs/2501.15342v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15342.TwoPointEnergy
public import TauCeti.MeasureTheory.Function.Coarea.Critical
public import TauCeti.MeasureTheory.Function.Coarea.Real

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Two-Point Chord-Length Level Sets and Coarea Disintegration

Chord-length level-set decomposition, double-integral rotational and translational kernel
identities, coarea Jacobian, real coarea disintegration over chord lengths $r > 0$, and
almost-everywhere fiber-integral vanishing via test-kernel density in `arXiv:2501.15342v1`
(*Quasisteady patterns in interfaces: Folding and Faceting* by Vinh Nguyen, Keith Promislow, and
Brian Wetton), formalized under standard Lean axioms.

## Main declarations

- `paramSquare`, `twoPointDist`, `twoPointLevelSet`, `iUnion_twoPointLevelSet`,
  `paramSquare_eq_biUnion_twoPointLevelSet`, `twoPointLevelSet_zero_eq_diagonal`,
  `hausdorffMeasure_twoPointLevelSet_zero_eq`, `hausdorffMeasure_twoPointLevelSet_zero_lt_top`:
  ambient parameter square $[0, 1)^2$, chord-length map $u(s, \tilde s) = \|d(s, \tilde s)\|$,
  level-set decomposition $[0, 1)^2 = \bigcup_{r \ge 0} \mathrm{E}_r$, and diagonal
  characterization of $\mathrm{E}_0$.
- `surfaceIntegral_twoPointRot_eq_zero`, `doubleIntegral_twoPointRot_eq_zero`,
  `doubleIntegral_twoPointTrans_eq_zero`: double-integral rotational and translational kernel
  identities deduced from rigid-motion invariance and periodic integration by parts.
- `twoPointCoareaDenom`, `differentiableAt_twoPointDist`, `norm_fderiv_twoPointDist`,
  `normDet_adjoint_fderiv_twoPointDist`, `twoPointRotFiberIntegrand`,
  `twoPointTransFiberIntegrand`: coarea denominator, Jacobian norm-determinant formula, and
  rotational and translational fiber integrands.
- `ae_integrableOn_twoPointRotFiberIntegrand`, `ae_integrableOn_twoPointTransFiberIntegrand`,
  `doubleIntegral_twoPointRot_eq_coarea`, `doubleIntegral_twoPointTrans_eq_coarea`,
  `coarea_twoPointRot_eq_zero`, `coarea_twoPointTrans_eq_zero`,
  `ae_setIntegral_twoPointRotFiberIntegrand_eq_zero`,
  `ae_setIntegral_twoPointTransFiberIntegrand_eq_zero`: real coarea disintegration over $r > 0$
  and almost-everywhere fiber vanishing via test-kernel density.

## Source correspondence

Appendix Section 6.3 (`IA.tex:1309-1376`): Lemma 6 (`\ref{l:TP_invar}`, `\eqref{e:Ad-Rot}`,
`\eqref{e:Ad-Trans}`, `\eqref{e:Ad-Invar}`) and Remark 2 diagonal observation (`IA.tex:1379`).

## Formalization Notes

In `arXiv:2501.15342v1` (`IA.tex:1323-1328`), equations `\eqref{e:Ad-Rot}` and `\eqref{e:Ad-Trans}`
include a typographic trailing $\mathrm{d}r$ inside fiber integrals over $\mathrm{E}_r$ stated
for each fixed $r \ge 0$ (whereas `IA.tex:1360, 1368-1369` integrate with respect to $\mathrm{d}r$
only in the outer $\mathbb{R}_+$ integral). In `\eqref{e:Ad-Invar}` (`IA.tex:1351-1356`), expanding
$\mathbb{A}$ drops the nonzero factor $4$ and expanding $d = \gamma - \tilde\gamma$ in line 1355
flips the sign relative to line 1353 before flipping back in line 1368, leaving the vanishing
identity $0 = \dots$ unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory Measure PaperLib Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "CDiff" => ContDiff ℝ
local notation "DiffAt" => DifferentiableAt ℝ
local notation "pSp" => planarCurveSpeed
local notation "pT" => planarCurveTangent
local notation "pN" => planarCurveNormal
local notation "pK" => planarCurveCurv
local notation "sG" => surfaceGrad

private lemma ext_fin2 {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private lemma inner_fin2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma proj_cont (i : Fin 2) : Continuous (fun p : E2 ↦ p i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).continuous

private lemma icongr {f₁ f₂ : ℝ → ℝ} (h : ∀ s, f₁ s = f₂ s) :
    (∫ s in (0 : ℝ)..1, f₁ s) = ∫ s in (0 : ℝ)..1, f₂ s :=
  intervalIntegral.integral_congr fun s _ ↦ h s

/-! ### 1. Chord-length level-set decomposition and diagonal characterization -/

/-- Ambient parameter square $[0, 1) \times [0, 1) \subseteq \mathbb{R}^2$. -/
def paramSquare : Set E2 := {p | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1}
lemma paramSquare_def :
    paramSquare = {p : E2 | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1} := rfl
@[simp, grind =] lemma mem_paramSquare {p : E2} :
    p ∈ paramSquare ↔ p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1 := Iff.rfl
/-- Borel measurability of `paramSquare`. -/
lemma measurableSet_paramSquare : MeasurableSet paramSquare :=
  (measurableSet_Ico.preimage (proj_cont 0).measurable).inter
    (measurableSet_Ico.preimage (proj_cont 1).measurable)

/-- Euclidean chord-length function $u(s, \tilde s) = \|\gamma(s) - \gamma(\tilde s)\|$ on
$\mathbb{R}^2$. -/
noncomputable def twoPointDist (γ : ℝ → E2) (p : E2) : ℝ := ‖twoPointDisp γ (p 0) (p 1)‖
lemma twoPointDist_def (γ : ℝ → E2) (p : E2) :
    twoPointDist γ p = ‖twoPointDisp γ (p 0) (p 1)‖ := rfl
@[simp] lemma twoPointDist_nonneg (γ : ℝ → E2) (p : E2) : 0 ≤ twoPointDist γ p := norm_nonneg _
/-- Continuity of `twoPointDist γ` for continuous `γ`. -/
lemma continuous_twoPointDist {γ : ℝ → E2} (hγ : Continuous γ) : Continuous (twoPointDist γ) :=
  ((hγ.comp (proj_cont 0)).sub (hγ.comp (proj_cont 1))).norm

/-- Chord-length level set $\mathrm{E}_r = \{p \in [0, 1)^2 \mid \|d(p_0, p_1)\| = r\}$. -/
def twoPointLevelSet (γ : ℝ → E2) (r : ℝ) : Set E2 := {p ∈ paramSquare | twoPointDist γ p = r}
lemma twoPointLevelSet_def (γ : ℝ → E2) (r : ℝ) :
    twoPointLevelSet γ r = {p ∈ paramSquare | twoPointDist γ p = r} := rfl
@[simp, grind =] lemma mem_twoPointLevelSet {γ : ℝ → E2} {r : ℝ} {p : E2} :
    p ∈ twoPointLevelSet γ r ↔ p ∈ paramSquare ∧ twoPointDist γ p = r := Iff.rfl
lemma twoPointLevelSet_eq_inter_preimage (γ : ℝ → E2) (r : ℝ) :
    twoPointLevelSet γ r = paramSquare ∩ twoPointDist γ ⁻¹' {r} := rfl
/-- Borel measurability of `twoPointLevelSet γ r` for continuous `γ`. -/
lemma measurableSet_twoPointLevelSet {γ : ℝ → E2} (hγ : Continuous γ) (r : ℝ) :
    MeasurableSet (twoPointLevelSet γ r) :=
  measurableSet_paramSquare.inter
    ((measurableSet_singleton r).preimage (continuous_twoPointDist hγ).measurable)
lemma twoPointLevelSet_eq_empty_of_neg {γ : ℝ → E2} {r : ℝ} (hr : r < 0) :
    twoPointLevelSet γ r = ∅ := by
  ext p; simp only [mem_twoPointLevelSet, mem_empty_iff_false, iff_false, not_and]
  intro _; linarith [twoPointDist_nonneg γ p]

/-- Level-set decomposition $\bigcup_{r \in [0, \infty)} \mathrm{E}_r = [0, 1)^2$ of the parameter
square by two-point chord length. -/
theorem iUnion_twoPointLevelSet (γ : ℝ → E2) :
    (⋃ r ∈ Ici (0 : ℝ), twoPointLevelSet γ r) = paramSquare := by
  ext p; simp only [mem_iUnion, mem_Ici, mem_twoPointLevelSet]
  exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨twoPointDist γ p, twoPointDist_nonneg γ p, hp, rfl⟩⟩

/-- Symmetric formulation $[0, 1)^2 = \bigcup_{r \ge 0} \mathrm{E}_r$ of the chord-length
decomposition. -/
theorem paramSquare_eq_biUnion_twoPointLevelSet (γ : ℝ → E2) :
    paramSquare = ⋃ r ≥ (0 : ℝ), twoPointLevelSet γ r := (iUnion_twoPointLevelSet γ).symm

/-- For a regular simple closed curve of period $1$, the zero-distance level set $\mathrm{E}_0$ is
the diagonal of $[0, 1)^2$. -/
theorem twoPointLevelSet_zero_eq_diagonal {γ : ℝ → E2}
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) :
    twoPointLevelSet γ 0 = {p ∈ paramSquare | p 0 = p 1} := by
  ext p
  simp only [mem_twoPointLevelSet, twoPointDist_def, twoPointDisp_def, norm_eq_zero, sub_eq_zero,
    mem_ofPred_eq, and_congr_right_iff]
  exact fun hp ↦ ⟨fun heq ↦ hγ.injOn_Ico hp.1 hp.2 heq, fun heq ↦ congrArg γ heq⟩

private noncomputable def diagLinearMap : ℝ →ₗ[ℝ] E2 where
  toFun s := WithLp.toLp 2 ![s, s]
  map_add' _ _ := ext_fin2 rfl rfl
  map_smul' _ _ := ext_fin2 rfl rfl

private lemma image_diagLinearMap_Ico :
    diagLinearMap '' Ico (0 : ℝ) 1 = {p ∈ paramSquare | p 0 = p 1} := by
  ext p; simp only [mem_image, mem_Ico, mem_ofPred_eq, mem_paramSquare]
  refine ⟨?_, fun ⟨⟨hp0, _⟩, h01⟩ ↦ ⟨p 0, hp0, ext_fin2 rfl h01⟩⟩
  rintro ⟨s, hs, rfl⟩; exact ⟨⟨hs, hs⟩, rfl⟩

/-- Exact one-dimensional Hausdorff measure $\mathcal{H}^1(\mathrm{E}_0) = \sqrt{2}$ of the
diagonal level set of a regular simple closed curve of period $1$. -/
theorem hausdorffMeasure_twoPointLevelSet_zero_eq {γ : ℝ → E2}
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) :
    μH[1] (twoPointLevelSet γ 0) = ENNReal.ofReal (√2) := by
  rw [twoPointLevelSet_zero_eq_diagonal hγ, ← image_diagLinearMap_Ico]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have himg := diagLinearMap.hausdorffMeasure_image (Ico (0 : ℝ) 1)
  rw [hfin, Nat.cast_one, hausdorffMeasure_real, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
    mul_one, LinearMap.normDet_eq_norm_apply_one] at himg
  have hnorm : ‖diagLinearMap 1‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin2]
    change √((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = √2; norm_num
  rwa [hnorm] at himg

/-- Finiteness $\mathcal{H}^1(\mathrm{E}_0) < \infty$ of the diagonal level set for a regular
simple closed curve of period $1$. -/
theorem hausdorffMeasure_twoPointLevelSet_zero_lt_top {γ : ℝ → E2}
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) :
    μH[1] (twoPointLevelSet γ 0) < ⊤ := by
  rw [hausdorffMeasure_twoPointLevelSet_zero_eq hγ]; exact ENNReal.ofReal_lt_top

/-! ### 2. Double-integral rotational and translational kernel identities -/

section DoubleIntegralIdentities
variable {A : ℝ → ℝ} {γ : ℝ → E2}

private lemma inner_twoPointForce_eq {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A) (hγ : CDiff 1 γ)
    (s : ℝ) (w : E2) :
    ⟪twoPointForce A γ s, w⟫ = 4 * ∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) * ⟪twoPointDisp γ s ts, w⟫ * pSp γ ts := by
  let L : E2 →L[ℝ] ℝ := innerSL ℝ w
  have hd : Continuous (fun ts ↦ twoPointDisp γ s ts) := continuous_const.sub hγ.continuous
  have hi : IntervalIntegrable (fun ts ↦ (deriv A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) •
      twoPointDisp γ s ts) volume 0 1 := ((((hA.continuous_deriv le_rfl).comp
    (hd.norm.pow 2)).mul (hγ.continuous_deriv le_rfl).norm).smul hd).intervalIntegrable 0 1
  rw [twoPointForce_def, real_inner_smul_left, real_inner_comm]
  change 4 * L (∫ ts in (0 : ℝ)..1, _) = _
  rw [← L.intervalIntegral_comp_comm hi]; congr 1
  exact icongr fun ts ↦ by
    simp only [L, innerSL_apply_apply, real_inner_smul_right, real_inner_comm w]; ring

/-- Single-integral rotational identity $\int_0^1 \bigl(\langle \mathbb{A}, n \rangle
\langle \gamma, \tau \rangle - \langle \mathbb{A}, \tau \rangle \langle \gamma, n \rangle\bigr)
g\,\mathrm{d}s = 0$ proved from rigid-rotation orthogonality, $\nabla_s n = \kappa\tau$, periodic
integration by parts, and $\nabla_s \mathrm{B} = \langle \mathbb{A}, \tau \rangle$. -/
theorem surfaceIntegral_twoPointRot_eq_zero (hA : CDiff 1 A) (hγ : CDiff 2 γ)
    (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) :
    (∫ s in (0 : ℝ)..1,
      (⟪twoPointForce A γ s, pN γ s⟫ * ⟪γ s, pT γ s⟫ -
        ⟪twoPointForce A γ s, pT γ s⟫ * ⟪γ s, pN γ s⟫) * pSp γ s) = 0 := by
  have hγ1 : CDiff 1 γ := hγ.of_le one_le_two
  have hγ11 : CDiff (1 + 1) γ := by convert hγ using 2; norm_num
  have hg_ne : ∀ s, pSp γ s ≠ 0 := fun s ↦ (planarCurveSpeed_ne_zero_iff γ s).mpr (hreg s)
  have hrot := surfacePairInner_twoPointExtrinsicGrad_rigidRotVel_eq_zero hA hγ hγ_per hreg
  rw [surfacePairInner_twoPointExtrinsicGrad] at hrot
  let u : ℝ → ℝ := fun s ↦ ⟪γ s, pN γ s⟫
  have hu_cd : CDiff 1 u := hγ1.inner ℝ (contDiff_planarCurveNormal (n := 1) hγ11 hreg)
  have hu_per : Periodic u 1 := fun s ↦ by
    simp only [u, hγ_per s, periodic_planarCurveNormal hγ_per s]
  have hsgu (s : ℝ) : sG (pSp γ) u s = pK γ s * ⟪γ s, pT γ s⟫ := by
    rw [surfaceGrad_inner (hγ1.differentiable one_ne_zero s)
        ((contDiff_planarCurveNormal (n := 1) hγ11 hreg).differentiable one_ne_zero s),
      surfaceGrad_curve_eq_planarCurveTangent, inner_planarCurveTangent_planarCurveNormal,
      zero_add, surfaceGrad_planarCurveNormal_eq hγ hreg s, real_inner_smul_right]
  have hB_cd : CDiff 1 (twoPointScalarDensity A γ) := contDiff_one_twoPointScalarDensity hA hγ1
  have hibp := surfaceInner_surfaceGrad_eq_neg hu_cd hB_cd hu_per
    (periodic_twoPointScalarDensity hγ_per) hg_ne
  rw [surfaceInner_def, surfaceInner_def] at hibp
  have hFc := continuous_twoPointForce hA hγ1
  have hgc := (contDiff_planarCurveSpeed (n := 1) hγ11 hreg).continuous
  have hTc := (contDiff_planarCurveTangent (n := 1) hγ11 hreg).continuous
  have hNc := (contDiff_planarCurveNormal (n := 1) hγ11 hreg).continuous
  have hi1 : IntervalIntegrable
      (fun s ↦ ⟪twoPointForce A γ s, pN γ s⟫ * ⟪γ s, pT γ s⟫ * pSp γ s) volume 0 1 :=
    (((hFc.inner hNc).mul (hγ.continuous.inner hTc)).mul hgc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun s ↦ pK γ s * twoPointScalarDensity A γ s * ⟪γ s, pT γ s⟫ * pSp γ s) volume 0 1 := by
    have heq : (fun s ↦ pK γ s * twoPointScalarDensity A γ s * ⟪γ s, pT γ s⟫ * pSp γ s) =
        fun s ↦ sG (pSp γ) u s * twoPointScalarDensity A γ s * pSp γ s :=
      funext fun s ↦ by rw [hsgu s]; ring
    rw [heq]
    exact (((contDiff_surfaceGrad (n := 0) (contDiff_zero.mpr hgc) hg_ne
      (by simpa using hu_cd)).continuous.mul hB_cd.continuous).mul hgc).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable
      (fun s ↦ ⟪twoPointForce A γ s, pT γ s⟫ * ⟪γ s, pN γ s⟫ * pSp γ s) volume 0 1 :=
    (((hFc.inner hTc).mul (hγ.continuous.inner hNc)).mul hgc).intervalIntegrable 0 1
  have hsplit1 : (∫ s in (0 : ℝ)..1,
      (⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) *
        (rigidRotVel γ).1 s * pSp γ s) =
      (∫ s in (0 : ℝ)..1, ⟪twoPointForce A γ s, pN γ s⟫ * ⟪γ s, pT γ s⟫ * pSp γ s) +
        ∫ s in (0 : ℝ)..1, sG (pSp γ) u s * twoPointScalarDensity A γ s * pSp γ s := by
    rw [← intervalIntegral.integral_add hi1 (by
      convert hi2 using 1; ext s; rw [hsgu s]; ring)]
    exact icongr fun s ↦ by rw [rigidRotVel_fst_apply, hsgu s]; ring
  have hibp' : (∫ s in (0 : ℝ)..1, sG (pSp γ) u s * twoPointScalarDensity A γ s * pSp γ s) =
      -∫ s in (0 : ℝ)..1, ⟪twoPointForce A γ s, pT γ s⟫ * ⟪γ s, pN γ s⟫ * pSp γ s := by
    refine hibp.trans ?_
    congr 1
    exact icongr fun s ↦ by rw [surfaceGrad_twoPointScalarDensity hA hγ1 s]; ring
  rw [show (fun s ↦ (⟪twoPointForce A γ s, pN γ s⟫ * ⟪γ s, pT γ s⟫ -
      ⟪twoPointForce A γ s, pT γ s⟫ * ⟪γ s, pN γ s⟫) * pSp γ s) =
      fun s ↦ ⟪twoPointForce A γ s, pN γ s⟫ * ⟪γ s, pT γ s⟫ * pSp γ s -
        ⟪twoPointForce A γ s, pT γ s⟫ * ⟪γ s, pN γ s⟫ * pSp γ s from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub hi1 hi3]
  linarith [hrot, hsplit1, hibp']

/-- Double-integral rotational identity: for every $C^1$ interaction kernel $\mathrm{A}$ and
$1$-periodic $C^2$ regular curve $\gamma$,
`0 = ∫ s in 0..1, (∫ ts in 0..1, A'(|d|^2) * ((n·γ̃)(τ·γ) - (n·γ)(γ̃·τ)) * g(ts)) * g(s)`. -/
theorem doubleIntegral_twoPointRot_eq_zero (hA : CDiff 1 A) (hγ : CDiff 2 γ)
    (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) :
    0 = ∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        (⟪pN γ s, γ ts⟫ * ⟪pT γ s, γ s⟫ - ⟪pN γ s, γ s⟫ * ⟪γ ts, pT γ s⟫) *
        pSp γ ts) * pSp γ s := by
  have hγ1 : CDiff 1 γ := hγ.of_le one_le_two
  have h0 := surfaceIntegral_twoPointRot_eq_zero hA hγ hγ_per hreg
  have hinner (s : ℝ) :
      ⟪twoPointForce A γ s, pN γ s⟫ * ⟪γ s, pT γ s⟫ -
          ⟪twoPointForce A γ s, pT γ s⟫ * ⟪γ s, pN γ s⟫ =
        (-4) * ∫ ts in (0 : ℝ)..1, deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
          (⟪pN γ s, γ ts⟫ * ⟪pT γ s, γ s⟫ - ⟪pN γ s, γ s⟫ * ⟪γ ts, pT γ s⟫) * pSp γ ts := by
    have hd : Continuous (fun ts ↦ twoPointDisp γ s ts) := continuous_const.sub hγ.continuous
    have hgc : Continuous (pSp γ) := (hγ1.continuous_deriv le_rfl).norm
    have hi (w : E2) : IntervalIntegrable
        (fun ts ↦ deriv A (‖twoPointDisp γ s ts‖ ^ 2) * ⟪twoPointDisp γ s ts, w⟫ * pSp γ ts)
        volume 0 1 :=
      ((((hA.continuous_deriv le_rfl).comp (hd.norm.pow 2)).mul
        (hd.inner continuous_const)).mul hgc).intervalIntegrable 0 1
    rw [inner_twoPointForce_eq hA hγ1 s (pN γ s), inner_twoPointForce_eq hA hγ1 s (pT γ s),
      mul_assoc (4 : ℝ), mul_assoc (4 : ℝ),
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      show (4 : ℝ) * (∫ ts in (0 : ℝ)..1, deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
          ⟪twoPointDisp γ s ts, pN γ s⟫ * pSp γ ts * ⟪γ s, pT γ s⟫) -
        4 * (∫ ts in (0 : ℝ)..1, deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
          ⟪twoPointDisp γ s ts, pT γ s⟫ * pSp γ ts * ⟪γ s, pN γ s⟫) =
        4 * ((∫ ts in (0 : ℝ)..1, deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
          ⟪twoPointDisp γ s ts, pN γ s⟫ * pSp γ ts * ⟪γ s, pT γ s⟫) -
          ∫ ts in (0 : ℝ)..1, deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
          ⟪twoPointDisp γ s ts, pT γ s⟫ * pSp γ ts * ⟪γ s, pN γ s⟫) by ring,
      ← intervalIntegral.integral_sub ((hi (pN γ s)).mul_const _) ((hi (pT γ s)).mul_const _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine icongr fun ts ↦ ?_
    simp only [twoPointDisp_def, inner_sub_left]
    rw [real_inner_comm (γ s) (pN γ s), real_inner_comm (γ ts) (pN γ s),
      real_inner_comm (γ s) (pT γ s)]
    ring
  have h4 : (-4 : ℝ) * ∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        (⟪pN γ s, γ ts⟫ * ⟪pT γ s, γ s⟫ - ⟪pN γ s, γ s⟫ * ⟪γ ts, pT γ s⟫) *
        pSp γ ts) * pSp γ s = 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine (icongr fun s ↦ ?_).trans h0
    rw [hinner s]; ring
  linarith

/-- Double-integral translational identity: for every $v_0 \in \mathbb{R}^2$, $C^1$ interaction
kernel $\mathrm{A}$, and $1$-periodic $C^2$ regular curve $\gamma$,
`0 = ∫ s in 0..1, (∫ ts in 0..1, A'(|d|^2) * ((n·d)(v₀·n) + (τ·d)(v₀·τ)) * g(ts)) * g(s)`. -/
theorem doubleIntegral_twoPointTrans_eq_zero (hA : CDiff 1 A) (hγ : CDiff 2 γ)
    (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) (v₀ : E2) :
    0 = ∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        (⟪pN γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pN γ s⟫ +
          ⟪pT γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pT γ s⟫) *
        pSp γ ts) * pSp γ s := by
  have hγ1 : CDiff 1 γ := hγ.of_le one_le_two
  have hγ11 : CDiff (1 + 1) γ := by convert hγ using 2; norm_num
  have hg_ne : ∀ s, pSp γ s ≠ 0 := fun s ↦ (planarCurveSpeed_ne_zero_iff γ s).mpr (hreg s)
  have htr := surfacePairInner_twoPointExtrinsicGrad_rigidTransVel_eq_zero hA hγ hγ_per hreg v₀
  rw [surfacePairInner_twoPointExtrinsicGrad] at htr
  let w : ℝ → ℝ := fun s ↦ ⟪v₀, pT γ s⟫
  have hw_cd : CDiff 1 w := contDiff_const.inner ℝ (contDiff_planarCurveTangent (n := 1) hγ11 hreg)
  have hw_per : Periodic w 1 := (periodic_rigidTransVel hγ_per v₀).2
  have hsgw (s : ℝ) : sG (pSp γ) w s = -(pK γ s * ⟪v₀, pN γ s⟫) := by
    rw [surfaceGrad_inner (differentiableAt_const v₀)
        ((contDiff_planarCurveTangent (n := 1) hγ11 hreg).differentiable one_ne_zero s),
      surfaceGrad_const, inner_zero_left, zero_add, surfaceGrad_planarCurveTangent_eq hγ hreg s,
      neg_smul, inner_neg_right, real_inner_smul_right]
  have hB_cd : CDiff 1 (twoPointScalarDensity A γ) := contDiff_one_twoPointScalarDensity hA hγ1
  have hibp := surfaceInner_surfaceGrad_eq_neg hw_cd hB_cd hw_per
    (periodic_twoPointScalarDensity hγ_per) hg_ne
  rw [surfaceInner_def, surfaceInner_def] at hibp
  have hFc := continuous_twoPointForce hA hγ1
  have hgc := (contDiff_planarCurveSpeed (n := 1) hγ11 hreg).continuous
  have hTc := (contDiff_planarCurveTangent (n := 1) hγ11 hreg).continuous
  have hNc := (contDiff_planarCurveNormal (n := 1) hγ11 hreg).continuous
  have hi1 : IntervalIntegrable
      (fun s ↦ ⟪twoPointForce A γ s, pN γ s⟫ * ⟪v₀, pN γ s⟫ * pSp γ s) volume 0 1 :=
    (((hFc.inner hNc).mul (continuous_const.inner hNc)).mul hgc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun s ↦ pK γ s * twoPointScalarDensity A γ s * ⟪v₀, pN γ s⟫ * pSp γ s) volume 0 1 := by
    have heq : (fun s ↦ pK γ s * twoPointScalarDensity A γ s * ⟪v₀, pN γ s⟫ * pSp γ s) =
        fun s ↦ -(sG (pSp γ) w s * twoPointScalarDensity A γ s * pSp γ s) :=
      funext fun s ↦ by rw [hsgw s]; ring
    rw [heq]
    exact ((((contDiff_surfaceGrad (n := 0) (contDiff_zero.mpr hgc) hg_ne
      (by simpa using hw_cd)).continuous.mul hB_cd.continuous).mul hgc).neg).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable
      (fun s ↦ ⟪twoPointForce A γ s, pT γ s⟫ * ⟪v₀, pT γ s⟫ * pSp γ s) volume 0 1 :=
    (((hFc.inner hTc).mul (continuous_const.inner hTc)).mul hgc).intervalIntegrable 0 1
  have hsingle : (∫ s in (0 : ℝ)..1,
      (⟪twoPointForce A γ s, pN γ s⟫ * ⟪v₀, pN γ s⟫ +
        ⟪twoPointForce A γ s, pT γ s⟫ * ⟪v₀, pT γ s⟫) * pSp γ s) = 0 := by
    have hsplit : (∫ s in (0 : ℝ)..1,
        (⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) *
          (rigidTransVel γ v₀).1 s * pSp γ s) =
        (∫ s in (0 : ℝ)..1, ⟪twoPointForce A γ s, pN γ s⟫ * ⟪v₀, pN γ s⟫ * pSp γ s) -
          ∫ s in (0 : ℝ)..1, sG (pSp γ) w s * twoPointScalarDensity A γ s * pSp γ s := by
      rw [← intervalIntegral.integral_sub hi1 (by
        convert hi2.neg using 1; ext s; rw [Pi.neg_apply, hsgw s]; ring)]
      exact icongr fun s ↦ by rw [rigidTransVel_fst_apply, hsgw s]; ring
    have hibp' : (∫ s in (0 : ℝ)..1, sG (pSp γ) w s * twoPointScalarDensity A γ s * pSp γ s) =
        -∫ s in (0 : ℝ)..1, ⟪twoPointForce A γ s, pT γ s⟫ * ⟪v₀, pT γ s⟫ * pSp γ s := by
      refine hibp.trans ?_
      congr 1
      exact icongr fun s ↦ by rw [surfaceGrad_twoPointScalarDensity hA hγ1 s]; ring
    rw [show (fun s ↦ (⟪twoPointForce A γ s, pN γ s⟫ * ⟪v₀, pN γ s⟫ +
        ⟪twoPointForce A γ s, pT γ s⟫ * ⟪v₀, pT γ s⟫) * pSp γ s) =
        fun s ↦ ⟪twoPointForce A γ s, pN γ s⟫ * ⟪v₀, pN γ s⟫ * pSp γ s +
          ⟪twoPointForce A γ s, pT γ s⟫ * ⟪v₀, pT γ s⟫ * pSp γ s from funext fun _ ↦ by ring,
      intervalIntegral.integral_add hi1 hi3]
    linarith [htr, hsplit, hibp']
  have hinner (s : ℝ) :
      ⟪twoPointForce A γ s, pN γ s⟫ * ⟪v₀, pN γ s⟫ +
          ⟪twoPointForce A γ s, pT γ s⟫ * ⟪v₀, pT γ s⟫ =
        4 * ∫ ts in (0 : ℝ)..1, deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
          (⟪pN γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pN γ s⟫ +
            ⟪pT γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pT γ s⟫) * pSp γ ts := by
    have hd : Continuous (fun ts ↦ twoPointDisp γ s ts) := continuous_const.sub hγ.continuous
    have hi (u : E2) : IntervalIntegrable
        (fun ts ↦ deriv A (‖twoPointDisp γ s ts‖ ^ 2) * ⟪twoPointDisp γ s ts, u⟫ * pSp γ ts)
        volume 0 1 :=
      ((((hA.continuous_deriv le_rfl).comp (hd.norm.pow 2)).mul
        (hd.inner continuous_const)).mul hgc).intervalIntegrable 0 1
    rw [inner_twoPointForce_eq hA hγ1 s (pN γ s), inner_twoPointForce_eq hA hγ1 s (pT γ s),
      mul_assoc (4 : ℝ), mul_assoc (4 : ℝ),
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← mul_add, ← intervalIntegral.integral_add ((hi (pN γ s)).mul_const _)
        ((hi (pT γ s)).mul_const _)]
    congr 1
    exact icongr fun ts ↦ by
      rw [real_inner_comm (twoPointDisp γ s ts) (pN γ s),
        real_inner_comm (twoPointDisp γ s ts) (pT γ s)]; ring
  have h4 : (4 : ℝ) * ∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        (⟪pN γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pN γ s⟫ +
          ⟪pT γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pT γ s⟫) *
        pSp γ ts) * pSp γ s = 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine (icongr fun s ↦ ?_).trans hsingle
    rw [hinner s]; ring
  linarith

end DoubleIntegralIdentities

/-! ### 3. Coarea Jacobian, disintegration, and almost-everywhere fiber invariants -/

/-- Coarea denominator $\bigl(g(s)^2 \langle d, \tau(s) \rangle^2 +
g(\tilde s)^2 \langle d, \tau(\tilde s) \rangle^2\bigr)^{1/2}$ at $p = (s, \tilde s)$. -/
noncomputable def twoPointCoareaDenom (γ : ℝ → E2) (p : E2) : ℝ :=
  √(pSp γ (p 0) ^ 2 * ⟪twoPointDisp γ (p 0) (p 1), pT γ (p 0)⟫ ^ 2 +
    pSp γ (p 1) ^ 2 * ⟪twoPointDisp γ (p 0) (p 1), pT γ (p 1)⟫ ^ 2)
lemma twoPointCoareaDenom_def (γ : ℝ → E2) (p : E2) :
    twoPointCoareaDenom γ p =
      √(pSp γ (p 0) ^ 2 * ⟪twoPointDisp γ (p 0) (p 1), pT γ (p 0)⟫ ^ 2 +
        pSp γ (p 1) ^ 2 * ⟪twoPointDisp γ (p 0) (p 1), pT γ (p 1)⟫ ^ 2) := rfl
@[simp] lemma twoPointCoareaDenom_nonneg (γ : ℝ → E2) (p : E2) :
    0 ≤ twoPointCoareaDenom γ p := Real.sqrt_nonneg _

private lemma speed_mul_inner_tangent (γ : ℝ → E2) (d : E2) (s : ℝ) :
    pSp γ s * ⟪d, pT γ s⟫ = ⟪d, deriv γ s⟫ := by
  by_cases hr : deriv γ s = 0
  · simp [planarCurveSpeed_def, hr]
  · rw [← real_inner_smul_right, smul_planarCurveTangent hr]

lemma twoPointCoareaDenom_eq_sqrt_deriv (γ : ℝ → E2) (p : E2) :
    twoPointCoareaDenom γ p =
      √(⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ ^ 2 +
        ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫ ^ 2) := by
  simp only [twoPointCoareaDenom_def, ← mul_pow, speed_mul_inner_tangent]

/-- Continuity of `twoPointCoareaDenom γ` for $C^1$ curves `γ`. -/
lemma continuous_twoPointCoareaDenom {γ : ℝ → E2} (hγ : CDiff 1 γ) :
    Continuous (twoPointCoareaDenom γ) := by
  rw [funext (twoPointCoareaDenom_eq_sqrt_deriv γ)]
  have hd := (hγ.continuous.comp (proj_cont 0)).sub (hγ.continuous.comp (proj_cont 1))
  have hdγ := hγ.continuous_deriv le_rfl
  exact Real.continuous_sqrt.comp
    (((hd.inner (hdγ.comp (proj_cont 0))).pow 2).add ((hd.inner (hdγ.comp (proj_cont 1))).pow 2))

/-- Rotational fiber integrand on $p = (s, \tilde s) \in \mathrm{E}_r$. -/
noncomputable def twoPointRotFiberIntegrand (γ : ℝ → E2) (p : E2) : ℝ :=
  ((⟪pN γ (p 0), γ (p 0)⟫ * ⟪γ (p 1), pT γ (p 0)⟫ -
      ⟪pN γ (p 0), γ (p 1)⟫ * ⟪γ (p 0), pT γ (p 0)⟫) /
    twoPointCoareaDenom γ p) * (pSp γ (p 0) * pSp γ (p 1))
lemma twoPointRotFiberIntegrand_def (γ : ℝ → E2) (p : E2) :
    twoPointRotFiberIntegrand γ p =
      ((⟪pN γ (p 0), γ (p 0)⟫ * ⟪γ (p 1), pT γ (p 0)⟫ -
          ⟪pN γ (p 0), γ (p 1)⟫ * ⟪γ (p 0), pT γ (p 0)⟫) /
        twoPointCoareaDenom γ p) * (pSp γ (p 0) * pSp γ (p 1)) := rfl

/-- Translational fiber integrand along $v_0 \in \mathbb{R}^2$ on $p = (s, \tilde s) \in
\mathrm{E}_r$. -/
noncomputable def twoPointTransFiberIntegrand (γ : ℝ → E2) (v₀ p : E2) : ℝ :=
  ((⟪pN γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pN γ (p 0), v₀⟫ +
      ⟪pT γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pT γ (p 0), v₀⟫) /
    twoPointCoareaDenom γ p) * (pSp γ (p 0) * pSp γ (p 1))
lemma twoPointTransFiberIntegrand_def (γ : ℝ → E2) (v₀ p : E2) :
    twoPointTransFiberIntegrand γ v₀ p =
      ((⟪pN γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pN γ (p 0), v₀⟫ +
          ⟪pT γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pT γ (p 0), v₀⟫) /
        twoPointCoareaDenom γ p) * (pSp γ (p 0) * pSp γ (p 1)) := rfl

section CoareaJacobian
variable {γ : ℝ → E2}

private noncomputable def twoPointDistGradVec (γ : ℝ → E2) (p : E2) : E2 :=
  (twoPointDist γ p)⁻¹ • WithLp.toLp 2
    ![⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫, -⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫]

private lemma norm_twoPointDistGradVec (γ : ℝ → E2) (p : E2) :
    ‖twoPointDistGradVec γ p‖ = twoPointCoareaDenom γ p / twoPointDist γ p := by
  rw [twoPointDistGradVec, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (twoPointDist_nonneg γ p)),
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 _)), norm_sq_fin2]
  change (twoPointDist γ p)⁻¹ * √(⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ ^ 2 +
      (-⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫) ^ 2) = _
  rw [neg_sq, ← twoPointCoareaDenom_eq_sqrt_deriv, inv_mul_eq_div]

private lemma hasFDerivAt_twoPointDist (hγ : CDiff 1 γ) {p : E2} (hne : twoPointDist γ p ≠ 0) :
    HasFDerivAt (twoPointDist γ) (innerSL ℝ (twoPointDistGradVec γ p)) p := by
  let pr₀ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let pr₁ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hd0 :=
    ((hγ.differentiable one_ne_zero (pr₀ p)).hasDerivAt.hasFDerivAt).comp p pr₀.hasFDerivAt
  have hd1 :=
    ((hγ.differentiable one_ne_zero (pr₁ p)).hasDerivAt.hasFDerivAt).comp p pr₁.hasFDerivAt
  let L : E2 →L[ℝ] E2 := (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ (p 0))).comp pr₀ -
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ (p 1))).comp pr₁
  have hD : HasFDerivAt (fun q : E2 ↦ twoPointDisp γ (q 0) (q 1)) L p := hd0.sub hd1
  have hsq := (hasStrictFDerivAt_norm_sq (twoPointDisp γ (p 0) (p 1))).hasFDerivAt.comp p hD
  have hrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hne)).comp_hasFDerivAt p hsq
  have heq_fn :
      ((fun x ↦ √x) ∘ ((fun x : E2 ↦ ‖x‖ ^ 2) ∘ fun q : E2 ↦ twoPointDisp γ (q 0) (q 1))) =
        twoPointDist γ := funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq_fn] at hrt
  refine hrt.congr_fderiv ?_; ext v
  rw [twoPointDistGradVec, innerSL_apply_apply, real_inner_smul_left, inner_fin2]
  simp only [L, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    pr₀, pr₁, PiLp.proj_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Real.sqrt_sq (twoPointDist_nonneg γ p), inner_sub_right, real_inner_smul_right]
  change 1 / (2 * twoPointDist γ p) * (2 * (v 0 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ -
      v 1 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫)) =
    (twoPointDist γ p)⁻¹ * (⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ * v 0 +
      -⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫ * v 1)
  field_simp [hne]; ring

/-- Differentiability of `twoPointDist γ` away from the zero-chord locus. -/
theorem differentiableAt_twoPointDist (hγ : CDiff 1 γ) {p : E2} (hne : twoPointDist γ p ≠ 0) :
    DiffAt (twoPointDist γ) p := (hasFDerivAt_twoPointDist hγ hne).differentiableAt

/-- Operator-norm identity $\|D u(p)\| = \mathrm{twoPointCoareaDenom}(\gamma, p) / u(p)$ away from
the zero-chord locus. -/
theorem norm_fderiv_twoPointDist (hγ : CDiff 1 γ) {p : E2} (hne : twoPointDist γ p ≠ 0) :
    ‖fderiv ℝ (twoPointDist γ) p‖ = twoPointCoareaDenom γ p / twoPointDist γ p := by
  rw [(hasFDerivAt_twoPointDist hγ hne).fderiv, innerSL_apply_norm, norm_twoPointDistGradVec]

/-- Coarea Jacobian identity $\mathrm{normDet}((D u(p))^\dagger) =
\mathrm{twoPointCoareaDenom}(\gamma, p) / u(p)$ away from the zero-chord locus. -/
theorem normDet_adjoint_fderiv_twoPointDist (hγ : CDiff 1 γ) {p : E2}
    (hne : twoPointDist γ p ≠ 0) :
    (fderiv ℝ (twoPointDist γ) p).adjoint.normDet =
      twoPointCoareaDenom γ p / twoPointDist γ p := by
  rw [ContinuousLinearMap.normDet_adjoint_eq_norm, norm_fderiv_twoPointDist hγ hne]

end CoareaJacobian

section CoareaDisintegration

private noncomputable def e2ToProdLp : E2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun p := WithLp.toLp 2 (p 0, p 1)
  invFun q := WithLp.toLp 2 ![q.ofLp.1, q.ofLp.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := ext_fin2 rfl rfl
  right_inv _ := rfl
  norm_map' p := by
    change ‖WithLp.toLp 2 (p 0, p 1)‖ = ‖p‖
    have hsq : ‖WithLp.toLp 2 (p 0, p 1)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_fin2]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (p 0, p 1)), norm_nonneg p]

private noncomputable def pairEquiv : E2 ≃ᵐ ℝ × ℝ :=
  e2ToProdLp.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
private lemma pairEquiv_symm_apply (q : ℝ × ℝ) :
    pairEquiv.symm q = WithLp.toLp 2 ![q.1, q.2] := rfl
private lemma continuous_pairEquiv_symm : Continuous pairEquiv.symm := by
  change Continuous (fun q : ℝ × ℝ ↦ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![q.1, q.2])
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd])
private lemma measurePreserving_pairEquiv : MeasurePreserving pairEquiv volume volume :=
  e2ToProdLp.measurePreserving.trans (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ)

private lemma setIntegral_paramSquare_eq_doubleIntegral {F : E2 → ℝ} (hF : Continuous F) :
    ∫ p in paramSquare, F p =
      ∫ s in (0 : ℝ)..1, ∫ ts in (0 : ℝ)..1, F (WithLp.toLp 2 ![s, ts]) := by
  have hmp := measurePreserving_pairEquiv.symm
  have hF_prod : Continuous (fun q : ℝ × ℝ ↦ F (pairEquiv.symm q)) :=
    hF.comp continuous_pairEquiv_symm
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ F (pairEquiv.symm q))
      (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) (volume.prod volume) :=
    (hF_prod.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have h1 : ∫ p in paramSquare, F p =
      ∫ q in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, F (pairEquiv.symm q) ∂(volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hmp.map_eq,
      setIntegral_map_equiv pairEquiv.symm F paramSquare]
    have hpre : pairEquiv.symm ⁻¹' paramSquare = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
      ext ⟨s, ts⟩; simp [pairEquiv_symm_apply]
    rw [hpre]
  rw [h1, setIntegral_prod _ hint]
  simp_rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rfl

private lemma volume_eq_zero_of_isolated_zeros {S : Set ℝ}
    (hiso : ∀ x ∈ S, ∃ ψ : ℝ → ℝ, (∀ y ∈ S, ψ y = 0) ∧ ∃ c ≠ 0, HasDerivAt ψ c x) :
    volume S = 0 := by
  have hball : ∀ x : S, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, |y - x.1| < r → y = x.1 := by
    rintro ⟨x, hx⟩; obtain ⟨ψ, hψ0, c, hc, hd⟩ := hiso x hx
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (ψ (x + t) - ψ x) ≠ 0 :=
      hd.tendsto_slope_zero.eventually (isOpen_ne.mem_nhds hc)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hne⟩ := hev
    refine ⟨r, hr, fun y hy hyd ↦ ?_⟩; by_contra hyx
    have hval := hne (by simpa [Real.dist_eq] using hyd) (sub_ne_zero.mpr hyx)
    simp [add_sub_cancel, hψ0 y hy, hψ0 x hx] at hval
  choose r hr_pos hr_iso using hball
  have hq1 (x : S) : ∃ q : ℚ, x.1 - r x / 2 < (q : ℝ) ∧ (q : ℝ) < x.1 :=
    exists_rat_btwn (by linarith [hr_pos x])
  have hq2 (x : S) : ∃ q : ℚ, x.1 < (q : ℝ) ∧ (q : ℝ) < x.1 + r x / 2 :=
    exists_rat_btwn (by linarith [hr_pos x])
  choose q1 hq1_lo hq1_hi using hq1; choose q2 hq2_lo hq2_hi using hq2
  have hinj : Injective (fun x : S ↦ (q1 x, q2 x)) := fun x y hxy ↦ by
    have h1 : (q1 x : ℝ) = (q1 y : ℝ) := by exact_mod_cast congrArg Prod.fst hxy
    have h2 : (q2 x : ℝ) = (q2 y : ℝ) := by exact_mod_cast congrArg Prod.snd hxy
    exact Subtype.ext (hr_iso x y.1 y.2 (abs_lt.mpr
      ⟨by linarith [hq1_lo x, hq1_hi y, h1, hr_pos x],
        by linarith [hq2_hi x, hq2_lo y, h2, hr_pos x]⟩)).symm
  have : Countable S := hinj.countable
  exact S.to_countable.measure_zero volume

private lemma inner_deriv_ne_zero_of_orth {u v d : E2} (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hdu : ⟪d, u⟫ = 0) (hdv : ⟪d, v⟫ = 0) : ⟪v, u⟫ ≠ 0 := by
  let e : E2 := ‖d‖⁻¹ • d
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have hu_eq := planarOutward90_decomp he u; have hv_eq := planarOutward90_decomp he v
  simp only [e, real_inner_smul_left, hdu, hdv, mul_zero, zero_smul, zero_add] at hu_eq hv_eq
  have ha : ⟪planarOutward90 e, u⟫ ≠ 0 := fun h0 ↦ hu (by rw [← hu_eq, h0, zero_smul])
  have hb : ⟪planarOutward90 e, v⟫ ≠ 0 := fun h0 ↦ hv (by rw [← hv_eq, h0, zero_smul])
  rw [← hu_eq, ← hv_eq, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_planarOutward90, he, one_pow, mul_one]
  exact mul_ne_zero hb ha

private def regSquare (γ : ℝ → E2) : Set E2 :=
  {p ∈ paramSquare | twoPointDist γ p ≠ 0 ∧ twoPointCoareaDenom γ p ≠ 0}

private lemma measurableSet_regSquare {γ : ℝ → E2} (hγ : CDiff 1 γ) :
    MeasurableSet (regSquare γ) :=
  measurableSet_paramSquare.inter
    (((measurableSet_singleton 0).compl.preimage
        (continuous_twoPointDist hγ.continuous).measurable).inter
      ((measurableSet_singleton 0).compl.preimage
        (continuous_twoPointCoareaDenom hγ).measurable))

private lemma volume_paramSquare_diff_regSquare {γ : ℝ → E2} (hγ : CDiff 1 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) :
    volume (paramSquare \ regSquare γ) = 0 := by
  have hm : MeasurableSet (paramSquare \ regSquare γ) :=
    measurableSet_paramSquare.diff (measurableSet_regSquare hγ)
  rw [← measurePreserving_pairEquiv.symm.map_eq,
    Measure.map_apply pairEquiv.symm.measurable hm, Measure.volume_eq_prod,
    Measure.prod_apply (pairEquiv.symm.measurable hm)]
  have hslice (s : ℝ) :
      volume (Prod.mk s ⁻¹' (pairEquiv.symm ⁻¹' (paramSquare \ regSquare γ))) = 0 := by
    let S₁ : Set ℝ := {ts | γ s = γ ts}
    let S₂ : Set ℝ :=
      {ts | γ s ≠ γ ts ∧ twoPointCoareaDenom γ (WithLp.toLp 2 ![s, ts]) = 0}
    have hsub : Prod.mk s ⁻¹' (pairEquiv.symm ⁻¹' (paramSquare \ regSquare γ)) ⊆ S₁ ∪ S₂ := by
      rintro ts ⟨hts_sq, hts_not⟩
      by_cases heq : γ s = γ ts
      · exact Or.inl heq
      · refine Or.inr ⟨heq, ?_⟩
        by_contra hden
        exact hts_not ⟨hts_sq, by
          simp [pairEquiv_symm_apply, twoPointDist_def, twoPointDisp_def, sub_eq_zero, heq], hden⟩
    have hv1 : volume S₁ = 0 := volume_eq_zero_of_isolated_zeros fun ts₀ hts₀ ↦
      ⟨fun ts ↦ ⟪γ ts - γ s, deriv γ ts₀⟫,
        fun ts hts ↦ by simp [S₁] at hts; simp [hts],
        ‖deriv γ ts₀‖ ^ 2, pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg ts₀)),
        (((hγ.differentiable one_ne_zero ts₀).hasDerivAt.sub_const (γ s)).inner ℝ
          (hasDerivAt_const ts₀ (deriv γ ts₀))).congr_deriv (by
            rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq])⟩
    have hv2 : volume S₂ = 0 := volume_eq_zero_of_isolated_zeros fun ts₀ ⟨hne, hden⟩ ↦ by
      rw [twoPointCoareaDenom_eq_sqrt_deriv, Real.sqrt_eq_zero'] at hden
      have hp0 : (WithLp.toLp 2 ![s, ts₀] : E2) 0 = s := rfl
      have hp1 : (WithLp.toLp 2 ![s, ts₀] : E2) 1 = ts₀ := rfl
      rw [hp0, hp1] at hden
      have hd0 : ⟪twoPointDisp γ s ts₀, deriv γ s⟫ = 0 := by
        nlinarith [sq_nonneg ⟪twoPointDisp γ s ts₀, deriv γ s⟫,
          sq_nonneg ⟪twoPointDisp γ s ts₀, deriv γ ts₀⟫]
      have hd1 : ⟪twoPointDisp γ s ts₀, deriv γ ts₀⟫ = 0 := by
        nlinarith [sq_nonneg ⟪twoPointDisp γ s ts₀, deriv γ s⟫,
          sq_nonneg ⟪twoPointDisp γ s ts₀, deriv γ ts₀⟫]
      have hvu : ⟪deriv γ ts₀, deriv γ s⟫ ≠ 0 :=
        inner_deriv_ne_zero_of_orth (sub_ne_zero.mpr hne) (hreg s) (hreg ts₀) hd0 hd1
      refine ⟨fun ts ↦ ⟪γ s - γ ts, deriv γ s⟫, fun ts ⟨_, hden'⟩ ↦ ?_,
        -⟪deriv γ ts₀, deriv γ s⟫, neg_ne_zero.mpr hvu, ?_⟩
      · rw [twoPointCoareaDenom_eq_sqrt_deriv, Real.sqrt_eq_zero'] at hden'
        change ⟪γ s - γ ts, deriv γ s⟫ ^ 2 + ⟪γ s - γ ts, deriv γ ts⟫ ^ 2 ≤ 0 at hden'
        nlinarith [sq_nonneg ⟪γ s - γ ts, deriv γ s⟫, sq_nonneg ⟪γ s - γ ts, deriv γ ts⟫]
      · exact (((hasDerivAt_const ts₀ (γ s)).sub
          (hγ.differentiable one_ne_zero ts₀).hasDerivAt).inner ℝ
          (hasDerivAt_const ts₀ (deriv γ s))).congr_deriv (by simp)
    exact measure_mono_null hsub (measure_union_null hv1 hv2)
  simp_rw [hslice, lintegral_zero]

private lemma lipschitzWith_twoPointDist {γ : ℝ → E2} (hγ : CDiff 1 γ) (hγ_per : Periodic γ 1) :
    ∃ K : ℝ≥0, LipschitzWith K (twoPointDist γ) := by
  have hd_per : Periodic (deriv γ) 1 := fun s ↦ by
    rw [← deriv_comp_add_const γ 1 s, funext hγ_per]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hγ.continuous_deriv le_rfl).continuousOn
  let M : ℝ≥0 := Real.toNNReal C
  have hM (s : ℝ) : ‖deriv γ s‖₊ ≤ M := by
    let u := s - (⌊s⌋ : ℝ)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s),
      by linarith [Int.lt_floor_add_one s]⟩
    have heq : deriv γ s = deriv γ u := by
      have hz := hd_per.zsmul ⌊s⌋ u
      simpa [u, zsmul_eq_mul] using hz
    rw [← NNReal.coe_le_coe, coe_nnNorm, heq]
    exact (hC u hu).trans (Real.le_coe_toNNReal C)
  have hLipγ : LipschitzWith M γ :=
    lipschitzWith_of_nnNorm_deriv_le (hγ.differentiable one_ne_zero) hM
  let pr₀ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let pr₁ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : LipschitzWith (M * ‖pr₀‖₊) (fun p : E2 ↦ γ (p 0)) := hLipγ.comp pr₀.lipschitzWith
  have h1 : LipschitzWith (M * ‖pr₁‖₊) (fun p : E2 ↦ γ (p 1)) := hLipγ.comp pr₁.lipschitzWith
  exact ⟨1 * (M * ‖pr₀‖₊ + M * ‖pr₁‖₊), lipschitzWith_one_norm.comp (h0.sub h1)⟩

private lemma ae_levelSet_diff_regSquare_null {γ : ℝ → E2} (hγ : CDiff 1 γ)
    (hγ_per : Periodic γ 1) :
    ∀ᵐ r ∂volume, r ∈ Ioi (0 : ℝ) →
      μHE[1] (twoPointLevelSet γ r \ (regSquare γ ∩ twoPointDist γ ⁻¹' {r})) = 0 := by
  obtain ⟨K, hLip⟩ := lipschitzWith_twoPointDist hγ hγ_per
  have hdim : Module.finrank ℝ ℝ ≤ Module.finrank ℝ E2 := by simp
  have hcrit :=
    hLip.ae_euclideanHausdorffMeasure_setOf_fderiv_eq_zero_inter_preimage_eq_zero volume hdim
  rw [Module.finrank_self, finrank_euclideanSpace_fin] at hcrit
  filter_upwards [hcrit] with r hr hr_pos
  refine measure_mono_null (fun p hp ↦ ?_) hr
  rcases hp with ⟨⟨hp_sq, hpr⟩, hnot⟩
  have hne : twoPointDist γ p ≠ 0 := by rw [hpr]; exact (mem_Ioi.mp hr_pos).ne'
  have hden0 : twoPointCoareaDenom γ p = 0 := by
    by_contra hden; exact hnot ⟨⟨hp_sq, hne, hden⟩, hpr⟩
  have hfd0 : fderiv ℝ (twoPointDist γ) p = 0 := by
    rw [← norm_eq_zero, norm_fderiv_twoPointDist hγ hne, hden0, zero_div]
  exact ⟨hfd0, hpr⟩

private lemma surj_fderiv_on_regSquare {γ : ℝ → E2} (hγ : CDiff 1 γ) {p : E2}
    (hp : p ∈ regSquare γ) : Surjective (fderiv ℝ (twoPointDist γ) p) := by
  change Surjective (fderiv ℝ (twoPointDist γ) p).toLinearMap
  rw [← LinearMap.normDet_adjoint_pos_iff]
  change 0 < (fderiv ℝ (twoPointDist γ) p).adjoint.normDet
  rw [normDet_adjoint_fderiv_twoPointDist hγ hp.2.1]
  exact div_pos (lt_of_le_of_ne (twoPointCoareaDenom_nonneg γ p) (Ne.symm hp.2.2))
    (lt_of_le_of_ne (twoPointDist_nonneg γ p) (Ne.symm hp.2.1))

/-- Signed real weighted coarea formula on `regSquare γ`. -/
private lemma signed_coarea_regSquare {γ : ℝ → E2} (hγ : CDiff 1 γ) {h : E2 → ℝ}
    (hh : Measurable h)
    (hint : IntegrableOn (fun p ↦ (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * h p)
      (regSquare γ)) :
    (∀ᵐ r, IntegrableOn h (regSquare γ ∩ twoPointDist γ ⁻¹' {r}) μHE[1]) ∧
      Integrable (fun r ↦ ∫ p in regSquare γ ∩ twoPointDist γ ⁻¹' {r}, h p ∂μHE[1]) volume ∧
      (∫ p in regSquare γ, (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * h p =
        ∫ r, ∫ p in regSquare γ ∩ twoPointDist γ ⁻¹' {r}, h p ∂μHE[1]) := by
  let s := regSquare γ
  have hs : NullMeasurableSet s volume := (measurableSet_regSquare hγ).nullMeasurableSet
  have hd : ∀ p ∈ s, DiffAt (twoPointDist γ) p :=
    fun _ hp ↦ differentiableAt_twoPointDist hγ hp.2.1
  have hsurj : ∀ p ∈ s, Surjective (fderiv ℝ (twoPointDist γ) p) :=
    fun _ hp ↦ surj_fderiv_on_regSquare hγ hp
  let hPos : E2 → ℝ≥0 := fun p ↦ Real.toNNReal (h p)
  let hNeg : E2 → ℝ≥0 := fun p ↦ Real.toNNReal (-h p)
  have hmP : Measurable hPos := hh.real_toNNReal
  have hmN : Measurable hNeg := hh.neg.real_toNNReal
  have hsub (p : E2) : (hPos p : ℝ) - (hNeg p : ℝ) = h p := by
    simp only [hPos, hNeg, Real.coe_toNNReal']
    rcases le_total 0 (h p) with hp0 | hp0
    · rw [max_eq_left hp0, max_eq_right (neg_nonpos.mpr hp0), sub_zero]
    · rw [max_eq_right hp0, max_eq_left (neg_nonneg.mpr hp0), zero_sub, neg_neg]
  have hJ_meas : Measurable (fun p ↦ (fderiv ℝ (twoPointDist γ) p).adjoint.normDet) :=
    ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp
        (measurable_fderiv ℝ (twoPointDist γ)))
  have hi_part {g : E2 → ℝ≥0} (hg : Measurable g) (hle : ∀ p, (g p : ℝ) ≤ |h p|) :
      IntegrableOn (fun p ↦ (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * (g p : ℝ)) s := by
    refine hint.norm.mono' (hJ_meas.mul hg.coe_nnreal_real).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have hJn : 0 ≤ (fderiv ℝ (twoPointDist γ) p).adjoint.normDet := LinearMap.normDet_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hJn (g p).coe_nonneg), norm_mul, Real.norm_of_nonneg hJn,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hle p) hJn
  have hiP := hi_part hmP fun p ↦ by
    simp only [hPos, Real.coe_toNNReal']; exact max_le (le_abs_self _) (abs_nonneg _)
  have hiN := hi_part hmN fun p ↦ by
    simp only [hNeg, Real.coe_toNNReal']; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hfP := ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul hs hd hsurj hmP hiP
  have hfN := ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul hs hd hsurj hmN hiN
  have hoP := integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
    hs hd hsurj hmP hiP
  have hoN := integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
    hs hd hsurj hmN hiN
  have hcP := integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber hs hd hsurj hmP hiP
  have hcN := integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber hs hd hsurj hmN hiN
  have hdim : Module.finrank ℝ E2 - Module.finrank ℝ ℝ = 1 := by simp
  rw [hdim] at hfP hfN hoP hoN hcP hcN
  have hm_fib (r : ℝ) : MeasurableSet (s ∩ twoPointDist γ ⁻¹' {r}) :=
    (measurableSet_regSquare hγ).inter
      ((measurableSet_singleton r).preimage (continuous_twoPointDist hγ.continuous).measurable)
  have hf : ∀ᵐ r, IntegrableOn h (s ∩ twoPointDist γ ⁻¹' {r}) μHE[1] := by
    filter_upwards [hfP, hfN] with r hrP hrN
    exact (hrP.sub hrN).congr_fun (fun p _ ↦ hsub p) (hm_fib r)
  have hae_int : (fun r ↦ ∫ p in s ∩ twoPointDist γ ⁻¹' {r}, h p ∂μHE[1]) =ᵐ[volume]
      fun r ↦ (∫ p in s ∩ twoPointDist γ ⁻¹' {r}, (hPos p : ℝ) ∂μHE[1]) -
        ∫ p in s ∩ twoPointDist γ ⁻¹' {r}, (hNeg p : ℝ) ∂μHE[1] := by
    filter_upwards [hfP, hfN] with r hrP hrN
    rw [← integral_sub hrP hrN]
    exact setIntegral_congr_fun (hm_fib r) fun p _ ↦ (hsub p).symm
  refine ⟨hf, (hoP.sub hoN).congr hae_int.symm, ?_⟩
  have hlhs : ∫ p in s, (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * h p =
      (∫ p in s, (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * (hPos p : ℝ)) -
        ∫ p in s, (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * (hNeg p : ℝ) := by
    rw [← integral_sub hiP hiN]
    exact setIntegral_congr_fun (measurableSet_regSquare hγ) fun p _ ↦ by rw [← mul_sub, hsub p]
  rw [hlhs, hcP, hcN, ← integral_sub hoP hoN]
  exact (integral_congr_ae hae_int).symm

private noncomputable def fiberFromNum (γ : ℝ → E2) (N : E2 → ℝ) (p : E2) : ℝ :=
  (N p / twoPointCoareaDenom γ p) * (pSp γ (p 0) * pSp γ (p 1))

private noncomputable def rotNum (γ : ℝ → E2) (p : E2) : ℝ :=
  ⟪pN γ (p 0), γ (p 0)⟫ * ⟪γ (p 1), pT γ (p 0)⟫ -
    ⟪pN γ (p 0), γ (p 1)⟫ * ⟪γ (p 0), pT γ (p 0)⟫

private noncomputable def transNum (γ : ℝ → E2) (v₀ p : E2) : ℝ :=
  ⟪pN γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pN γ (p 0), v₀⟫ +
    ⟪pT γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pT γ (p 0), v₀⟫

private lemma continuous_rotNum {γ : ℝ → E2} (hγ : CDiff 1 γ) (hreg : ∀ s, deriv γ s ≠ 0) :
    Continuous (rotNum γ) := by
  have hγ01 : CDiff (0 + 1) γ := by simpa using hγ
  have hTc := (contDiff_planarCurveTangent (n := 0) hγ01 hreg).continuous
  have hNc := (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous
  exact (((hNc.comp (proj_cont 0)).inner (hγ.continuous.comp (proj_cont 0))).mul
    ((hγ.continuous.comp (proj_cont 1)).inner (hTc.comp (proj_cont 0)))).sub
    (((hNc.comp (proj_cont 0)).inner (hγ.continuous.comp (proj_cont 1))).mul
      ((hγ.continuous.comp (proj_cont 0)).inner (hTc.comp (proj_cont 0))))

private lemma continuous_transNum {γ : ℝ → E2} (hγ : CDiff 1 γ) (hreg : ∀ s, deriv γ s ≠ 0)
    (v₀ : E2) : Continuous (transNum γ v₀) := by
  have hγ01 : CDiff (0 + 1) γ := by simpa using hγ
  have hTc := (contDiff_planarCurveTangent (n := 0) hγ01 hreg).continuous
  have hNc := (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous
  have hd := (hγ.continuous.comp (proj_cont 0)).sub (hγ.continuous.comp (proj_cont 1))
  exact (((hNc.comp (proj_cont 0)).inner hd).mul
    ((hNc.comp (proj_cont 0)).inner continuous_const)).add
    (((hTc.comp (proj_cont 0)).inner hd).mul ((hTc.comp (proj_cont 0)).inner continuous_const))

private lemma norm_inner_unit_mul {u₁ v₁ u₂ v₂ : E2} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ‖⟪u₁, v₁⟫ * ⟪u₂, v₂⟫‖ ≤ ‖v₁‖ * ‖v₂‖ := by
  rw [norm_mul]
  have h1 := norm_inner_le_norm (𝕜 := ℝ) u₁ v₁; rw [hu₁, one_mul] at h1
  have h2 := norm_inner_le_norm (𝕜 := ℝ) u₂ v₂; rw [hu₂, one_mul] at h2
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

private lemma rotNum_bound {γ : ℝ → E2} (hreg : ∀ s, deriv γ s ≠ 0) (p : E2) :
    ‖rotNum γ p‖ ≤ 2 * ‖γ (p 0)‖ * twoPointDist γ p := by
  have heq : rotNum γ p =
      ⟪pN γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pT γ (p 0), γ (p 0)⟫ -
        ⟪pN γ (p 0), γ (p 0)⟫ * ⟪pT γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ := by
    simp only [rotNum, twoPointDisp_def, inner_sub_right]
    rw [real_inner_comm (pT γ (p 0)) (γ (p 0)), real_inner_comm (pT γ (p 0)) (γ (p 1))]; ring
  rw [heq]
  have hn1 := norm_planarCurveNormal (hreg (p 0))
  have ht1 := norm_planarCurveTangent (hreg (p 0))
  have hb1 := norm_inner_unit_mul (v₁ := twoPointDisp γ (p 0) (p 1)) (v₂ := γ (p 0)) hn1 ht1
  have hb2 := norm_inner_unit_mul (v₁ := γ (p 0)) (v₂ := twoPointDisp γ (p 0) (p 1)) hn1 ht1
  rw [← twoPointDist_def] at hb1 hb2
  exact (norm_sub_le _ _).trans (by linarith)

private lemma transNum_bound {γ : ℝ → E2} (hreg : ∀ s, deriv γ s ≠ 0) (v₀ p : E2) :
    ‖transNum γ v₀ p‖ ≤ 2 * ‖v₀‖ * twoPointDist γ p := by
  have hn1 := norm_planarCurveNormal (hreg (p 0))
  have ht1 := norm_planarCurveTangent (hreg (p 0))
  have hb1 := norm_inner_unit_mul (v₁ := twoPointDisp γ (p 0) (p 1)) (v₂ := v₀) hn1 hn1
  have hb2 := norm_inner_unit_mul (v₁ := twoPointDisp γ (p 0) (p 1)) (v₂ := v₀) ht1 ht1
  rw [← twoPointDist_def] at hb1 hb2
  exact (norm_add_le _ _).trans (by linarith)

private lemma regSquare_subset_closedBall {γ : ℝ → E2} :
    regSquare γ ⊆ Metric.closedBall (0 : E2) 2 := fun p hp ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_fin2]; nlinarith [hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2]
  nlinarith [norm_nonneg p]

private lemma restrict_levelSet_eq_regSquare {γ : ℝ → E2} {r : ℝ}
    (hnull : μHE[1] (twoPointLevelSet γ r \ (regSquare γ ∩ twoPointDist γ ⁻¹' {r})) = 0) :
    (μHE[1] : Measure E2).restrict (twoPointLevelSet γ r) =
      (μHE[1] : Measure E2).restrict (regSquare γ ∩ twoPointDist γ ⁻¹' {r}) := by
  have hemp : (regSquare γ ∩ twoPointDist γ ⁻¹' {r}) \ twoPointLevelSet γ r = ∅ :=
    sdiff_eq_empty.mpr fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨by rw [hemp, measure_empty], hnull⟩).symm

private lemma coarea_fiber_integrable {γ : ℝ → E2} (hγ : Calculus.IsRegularSimpleClosedCurve γ 1)
    {N B : E2 → ℝ} (hN : Continuous N) (hB : Continuous B)
    (hbnd : ∀ p, ‖N p‖ ≤ B p * twoPointDist γ p) :
    (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (fiberFromNum γ N) (twoPointLevelSet γ r) μHE[1]) ∧
    IntegrableOn (fun r ↦ ∫ p in twoPointLevelSet γ r, fiberFromNum γ N p ∂μHE[1])
      (Ioi (0 : ℝ)) volume := by
  have hγ1 := hγ.contDiff
  have hgc : Continuous (pSp γ) := (hγ1.continuous_deriv le_rfl).norm
  have hm_fib : Measurable (fiberFromNum γ N) :=
    (hN.measurable.div (continuous_twoPointCoareaDenom hγ1).measurable).mul
      ((hgc.comp (proj_cont 0)).mul (hgc.comp (proj_cont 1))).measurable
  have hJ_meas : Measurable (fun p ↦ (fderiv ℝ (twoPointDist γ) p).adjoint.normDet) :=
    ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp
        (measurable_fderiv ℝ (twoPointDist γ)))
  have hmaj_int : IntegrableOn (fun p : E2 ↦ B p * (pSp γ (p 0) * pSp γ (p 1))) (regSquare γ) :=
    ((hB.mul ((hgc.comp (proj_cont 0)).mul (hgc.comp (proj_cont 1)))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set regSquare_subset_closedBall
  have hint_J : IntegrableOn
      (fun p ↦ (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * fiberFromNum γ N p)
      (regSquare γ) := by
    refine hmaj_int.mono' (hJ_meas.mul hm_fib).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_regSquare hγ1)] with p hp
    rw [normDet_adjoint_fderiv_twoPointDist hγ1 hp.2.1, fiberFromNum]
    have hcancel : twoPointCoareaDenom γ p / twoPointDist γ p *
        (N p / twoPointCoareaDenom γ p * (pSp γ (p 0) * pSp γ (p 1))) =
        (N p / twoPointDist γ p) * (pSp γ (p 0) * pSp γ (p 1)) := by
      have hden := hp.2.2; have hdist := hp.2.1; field_simp [hden, hdist]
    have hsp_nn : 0 ≤ pSp γ (p 0) * pSp γ (p 1) :=
      mul_nonneg (planarCurveSpeed_nonneg γ _) (planarCurveSpeed_nonneg γ _)
    rw [hcancel, norm_mul, norm_div, Real.norm_of_nonneg (twoPointDist_nonneg γ p),
      Real.norm_of_nonneg hsp_nn]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (lt_of_le_of_ne (twoPointDist_nonneg γ p) (Ne.symm hp.2.1))).mpr (hbnd p))
      hsp_nn
  obtain ⟨hf_reg, houter, _⟩ := signed_coarea_regSquare hγ1 hm_fib hint_J
  refine ⟨?_, houter.integrableOn.congr ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hf_reg, ae_levelSet_diff_regSquare_null hγ1 hγ.periodic] with r hr hnull hr_pos
    rw [IntegrableOn, restrict_levelSet_eq_regSquare (hnull hr_pos)]; exact hr
  · change ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), _ = _
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_levelSet_diff_regSquare_null hγ1 hγ.periodic] with r hnull hr_pos
    exact congrArg (fun μ ↦ ∫ p, fiberFromNum γ N p ∂μ)
      (restrict_levelSet_eq_regSquare (hnull hr_pos)).symm

private lemma coarea_disintegration_num {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) {N : E2 → ℝ} (hN : Continuous N) :
    (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) * N (WithLp.toLp 2 ![s, ts]) * pSp γ ts) * pSp γ s) =
      ∫ r in Ioi (0 : ℝ), deriv A (r ^ 2) * r *
        (∫ p in twoPointLevelSet γ r, fiberFromNum γ N p ∂μHE[1]) := by
  have hγ1 := hγ.contDiff; have hreg := hγ.deriv_ne_zero
  have hgc : Continuous (pSp γ) := (hγ1.continuous_deriv le_rfl).norm
  have hdist := continuous_twoPointDist hγ1.continuous
  let F : E2 → ℝ := fun p ↦
    deriv A (twoPointDist γ p ^ 2) * N p * (pSp γ (p 0) * pSp γ (p 1))
  have hFc : Continuous F :=
    (((hA.continuous_deriv le_rfl).comp (hdist.pow 2)).mul hN).mul
      ((hgc.comp (proj_cont 0)).mul (hgc.comp (proj_cont 1)))
  let h : E2 → ℝ := fun p ↦
    (deriv A (twoPointDist γ p ^ 2) * twoPointDist γ p) * fiberFromNum γ N p
  have hm_fib : Measurable (fiberFromNum γ N) :=
    (hN.measurable.div (continuous_twoPointCoareaDenom hγ1).measurable).mul
      ((hgc.comp (proj_cont 0)).mul (hgc.comp (proj_cont 1))).measurable
  have hh_meas : Measurable h :=
    (((hA.continuous_deriv le_rfl).comp (hdist.pow 2)).mul hdist).measurable.mul hm_fib
  have hJ_eq : ∀ p ∈ regSquare γ,
      (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * h p = F p := fun p hp ↦ by
    rw [normDet_adjoint_fderiv_twoPointDist hγ1 hp.2.1]
    dsimp only [h, F, fiberFromNum]
    have hden := hp.2.2; have hdist_ne := hp.2.1; field_simp [hden, hdist_ne]
  have hF_int : IntegrableOn F (regSquare γ) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      regSquare_subset_closedBall
  obtain ⟨_, _, hcoarea⟩ := signed_coarea_regSquare hγ1 hh_meas
    (hF_int.congr_fun (fun p hp ↦ (hJ_eq p hp).symm) (measurableSet_regSquare hγ1))
  have hlhs1 : (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) * N (WithLp.toLp 2 ![s, ts]) * pSp γ ts) * pSp γ s) =
      ∫ p in paramSquare, F p := by
    rw [setIntegral_paramSquare_eq_doubleIntegral hFc]
    refine icongr fun s ↦ ?_; rw [← intervalIntegral.integral_mul_const]
    exact icongr fun ts ↦ by
      have h0 : (WithLp.toLp 2 ![s, ts] : E2) 0 = s := rfl
      have h1 : (WithLp.toLp 2 ![s, ts] : E2) 1 = ts := rfl
      change deriv A (‖twoPointDisp γ s ts‖ ^ 2) * N (WithLp.toLp 2 ![s, ts]) * pSp γ ts * pSp γ s =
        deriv A (‖twoPointDisp γ ((WithLp.toLp 2 ![s, ts] : E2) 0)
            ((WithLp.toLp 2 ![s, ts] : E2) 1)‖ ^ 2) * N (WithLp.toLp 2 ![s, ts]) *
          (pSp γ ((WithLp.toLp 2 ![s, ts] : E2) 0) * pSp γ ((WithLp.toLp 2 ![s, ts] : E2) 1))
      rw [h0, h1]; ring
  have hlhs2 : ∫ p in paramSquare, F p =
      ∫ p in regSquare γ, (fderiv ℝ (twoPointDist γ) p).adjoint.normDet * h p := by
    have hemp : regSquare γ \ paramSquare = ∅ := sdiff_eq_empty.mpr fun _ hp ↦ hp.1
    rw [← Measure.restrict_congr_set (ae_eq_set.mpr
      ⟨by rw [hemp, measure_empty], volume_paramSquare_diff_regSquare hγ1 hreg⟩)]
    exact setIntegral_congr_fun (measurableSet_regSquare hγ1) fun p hp ↦ (hJ_eq p hp).symm
  rw [hlhs1, hlhs2, hcoarea]
  have hneg_zero : ∀ r ≤ (0 : ℝ),
      ∫ p in regSquare γ ∩ twoPointDist γ ⁻¹' {r}, h p ∂μHE[1] = 0 := fun r hr ↦ by
    have hemp : regSquare γ ∩ twoPointDist γ ⁻¹' {r} = ∅ := by
      ext p; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      exact fun hp hpr ↦ hp.2.1 (le_antisymm (hpr ▸ hr) (twoPointDist_nonneg γ p))
    rw [hemp, setIntegral_empty]
  have hsplit : (∫ r, ∫ p in regSquare γ ∩ twoPointDist γ ⁻¹' {r}, h p ∂μHE[1]) =
      ∫ r in Ioi (0 : ℝ), ∫ p in regSquare γ ∩ twoPointDist γ ⁻¹' {r}, h p ∂μHE[1] := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr]; exact hneg_zero r (not_lt.mp hr)
  rw [hsplit]; refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [ae_levelSet_diff_regSquare_null hγ1 hγ.periodic] with r hnull hr_pos
  have hm_fib_set : MeasurableSet (regSquare γ ∩ twoPointDist γ ⁻¹' {r}) :=
    (measurableSet_regSquare hγ1).inter ((measurableSet_singleton r).preimage hdist.measurable)
  have hconst : ∫ p in regSquare γ ∩ twoPointDist γ ⁻¹' {r}, h p ∂μHE[1] =
      deriv A (r ^ 2) * r *
        ∫ p in regSquare γ ∩ twoPointDist γ ⁻¹' {r}, fiberFromNum γ N p ∂μHE[1] := by
    rw [setIntegral_congr_fun (g := fun p ↦ (deriv A (r ^ 2) * r) * fiberFromNum γ N p)
      hm_fib_set fun p hp ↦ by have hpr : twoPointDist γ p = r := hp.2; dsimp only [h]; rw [hpr],
      MeasureTheory.integral_const_mul]
  rw [hconst]
  exact congrArg ((deriv A (r ^ 2) * r) * ·) (congrArg (fun μ ↦ ∫ p, fiberFromNum γ N p ∂μ)
    (restrict_levelSet_eq_regSquare (hnull hr_pos)).symm)

/-- Almost-everywhere $\mu_{\mathcal{H}\mathrm{E}}^1$-integrability of `twoPointRotFiberIntegrand`
along chord-length level sets $r > 0$. -/
theorem ae_integrableOn_twoPointRotFiberIntegrand {γ : ℝ → E2}
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (twoPointRotFiberIntegrand γ) (twoPointLevelSet γ r) μHE[1] :=
  (coarea_fiber_integrable hγ (continuous_rotNum hγ.contDiff hγ.deriv_ne_zero)
    (continuous_const.mul (hγ.contDiff.continuous.comp (proj_cont 0)).norm)
    (rotNum_bound hγ.deriv_ne_zero)).1

/-- Almost-everywhere $\mu_{\mathcal{H}\mathrm{E}}^1$-integrability of
`twoPointTransFiberIntegrand` along chord-length level sets $r > 0$. -/
theorem ae_integrableOn_twoPointTransFiberIntegrand {γ : ℝ → E2}
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) (v₀ : E2) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (twoPointTransFiberIntegrand γ v₀) (twoPointLevelSet γ r) μHE[1] :=
  (coarea_fiber_integrable hγ (continuous_transNum hγ.contDiff hγ.deriv_ne_zero v₀)
    continuous_const (transNum_bound hγ.deriv_ne_zero v₀)).1

/-- Coarea disintegration of the rotational double integral into chord-length level-set integrals
over $r \in (0, \infty)$. -/
theorem doubleIntegral_twoPointRot_eq_coarea {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) :
    (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        (⟪pN γ s, γ s⟫ * ⟪γ ts, pT γ s⟫ - ⟪pN γ s, γ ts⟫ * ⟪γ s, pT γ s⟫) *
        pSp γ ts) * pSp γ s) =
      ∫ r in Ioi (0 : ℝ), deriv A (r ^ 2) * r *
        (∫ p in twoPointLevelSet γ r, twoPointRotFiberIntegrand γ p ∂μHE[1]) :=
  coarea_disintegration_num hA hγ (continuous_rotNum hγ.contDiff hγ.deriv_ne_zero)

/-- Coarea disintegration of the translational double integral into chord-length level-set
integrals over $r \in (0, \infty)$. -/
theorem doubleIntegral_twoPointTrans_eq_coarea {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) (v₀ : E2) :
    (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        (⟪pN γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pN γ s⟫ +
          ⟪pT γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pT γ s⟫) *
        pSp γ ts) * pSp γ s) =
      ∫ r in Ioi (0 : ℝ), deriv A (r ^ 2) * r *
        (∫ p in twoPointLevelSet γ r, twoPointTransFiberIntegrand γ v₀ p ∂μHE[1]) := by
  refine (icongr fun s ↦ congrArg (· * pSp γ s) (icongr fun ts ↦ ?_)).trans
    (coarea_disintegration_num hA hγ (continuous_transNum hγ.contDiff hγ.deriv_ne_zero v₀))
  have h0 : (WithLp.toLp 2 ![s, ts] : E2) 0 = s := rfl
  have h1 : (WithLp.toLp 2 ![s, ts] : E2) 1 = ts := rfl
  change deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
      (⟪pN γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pN γ s⟫ +
        ⟪pT γ s, twoPointDisp γ s ts⟫ * ⟪v₀, pT γ s⟫) * pSp γ ts =
    deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
      (⟪pN γ ((WithLp.toLp 2 ![s, ts] : E2) 0),
          twoPointDisp γ ((WithLp.toLp 2 ![s, ts] : E2) 0) ((WithLp.toLp 2 ![s, ts] : E2) 1)⟫ *
          ⟪pN γ ((WithLp.toLp 2 ![s, ts] : E2) 0), v₀⟫ +
        ⟪pT γ ((WithLp.toLp 2 ![s, ts] : E2) 0),
          twoPointDisp γ ((WithLp.toLp 2 ![s, ts] : E2) 0) ((WithLp.toLp 2 ![s, ts] : E2) 1)⟫ *
          ⟪pT γ ((WithLp.toLp 2 ![s, ts] : E2) 0), v₀⟫) * pSp γ ts
  rw [h0, h1, real_inner_comm v₀ (pN γ s), real_inner_comm v₀ (pT γ s)]

/-- Coarea rotational vanishing identity over $r > 0$ for every $C^1$ interaction kernel
$\mathrm{A}$. -/
theorem coarea_twoPointRot_eq_zero {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) (hγ2 : CDiff 2 γ) :
    (∫ r in Ioi (0 : ℝ), deriv A (r ^ 2) * r *
      (∫ p in twoPointLevelSet γ r, twoPointRotFiberIntegrand γ p ∂μHE[1])) = 0 := by
  rw [← doubleIntegral_twoPointRot_eq_coarea hA hγ]
  have h0 := (doubleIntegral_twoPointRot_eq_zero hA hγ2 hγ.periodic hγ.deriv_ne_zero).symm
  have hneg : (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        (⟪pN γ s, γ s⟫ * ⟪γ ts, pT γ s⟫ - ⟪pN γ s, γ ts⟫ * ⟪γ s, pT γ s⟫) * pSp γ ts) * pSp γ s) =
      -∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
        deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
          (⟪pN γ s, γ ts⟫ * ⟪pT γ s, γ s⟫ - ⟪pN γ s, γ s⟫ * ⟪γ ts, pT γ s⟫) * pSp γ ts) *
        pSp γ s := by
    rw [← intervalIntegral.integral_neg]; refine icongr fun s ↦ ?_
    rw [← neg_mul, ← intervalIntegral.integral_neg]
    exact congrArg (· * pSp γ s) (icongr fun ts ↦ by rw [real_inner_comm (pT γ s) (γ s)]; ring)
  rw [hneg, h0, neg_zero]

/-- Coarea translational vanishing identity over $r > 0$ for every $v_0 \in \mathbb{R}^2$ and
$C^1$ interaction kernel $\mathrm{A}$. -/
theorem coarea_twoPointTrans_eq_zero {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) (hγ2 : CDiff 2 γ) (v₀ : E2) :
    (∫ r in Ioi (0 : ℝ), deriv A (r ^ 2) * r *
      (∫ p in twoPointLevelSet γ r, twoPointTransFiberIntegrand γ v₀ p ∂μHE[1])) = 0 := by
  rw [← doubleIntegral_twoPointTrans_eq_coarea hA hγ v₀]
  exact (doubleIntegral_twoPointTrans_eq_zero hA hγ2 hγ.periodic hγ.deriv_ne_zero v₀).symm

/-- Test-kernel density lemma: if a function $I \in L^1((0, \infty))$ integrates to zero against
$r \mapsto \mathrm{A}'(r^2) r$ for every $A \in C^1(\mathbb{R})$, then $I = 0$ almost everywhere on
$(0, \infty)$. -/
private lemma ae_eq_zero_on_Ioi_of_integral_deriv_sq_mul_eq_zero {I : ℝ → ℝ}
    (hI : IntegrableOn I (Ioi (0 : ℝ)) volume)
    (horth : ∀ A : ℝ → ℝ, CDiff 1 A → ∫ r in Ioi (0 : ℝ), deriv A (r ^ 2) * r * I r = 0) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), I r = 0 := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hI.locallyIntegrableOn ?_
  intro φ hφ hsupp htsupp
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ δ, φ x = 0 := by
    rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩; by_contra hx
      exact Set.notMem_empty x (hemp ▸ subset_tsupport φ (Function.mem_support.mpr hx))
    · obtain ⟨m, hm_mem, hm_le⟩ := hsupp.isCompact.exists_isMinOn hne continuous_id.continuousOn
      have hm_pos : 0 < m := htsupp hm_mem
      refine ⟨m / 2, half_pos hm_pos, fun x hx ↦ ?_⟩; by_contra hφx
      have hmx : m ≤ x := hm_le (subset_tsupport φ (Function.mem_support.mpr hφx)); linarith
  obtain ⟨δ, hδ_pos, hφ_zero⟩ := hδ
  let ψ : ℝ → ℝ := fun u ↦ φ (√u) / √u
  have hψ_zero : ∀ u < δ ^ 2, ψ u = 0 := fun u hu ↦ by
    dsimp only [ψ]; rcases le_or_gt u 0 with hu0 | hu0
    · rw [Real.sqrt_eq_zero_of_nonpos hu0, hφ_zero 0 hδ_pos.le, zero_div]
    · rw [hφ_zero (√u) (Real.sqrt_sq hδ_pos.le ▸ Real.sqrt_le_sqrt hu.le), zero_div]
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun u ↦ by
    rcases lt_or_ge u (δ ^ 2) with hu | hu
    · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Iio.mem_nhds hu) fun v hv ↦ hψ_zero v hv)
    · exact (hφ.continuous.continuousAt.comp Real.continuous_sqrt.continuousAt).div
        Real.continuous_sqrt.continuousAt
        (Real.sqrt_ne_zero'.mpr (lt_of_lt_of_le (sq_pos_of_pos hδ_pos) hu))
  let A : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ψ t
  have hA_deriv (x : ℝ) : HasDerivAt A (ψ x) x :=
    (hψ_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hA_cd : CDiff 1 A := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hA_deriv x).differentiableAt, (funext fun x ↦ (hA_deriv x).deriv) ▸ hψ_cont⟩
  have hsplit : (∫ r, φ r • I r) = ∫ r in Ioi (0 : ℝ), φ r * I r := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · simp [indicator_of_mem hr, smul_eq_mul]
    · rw [indicator_of_notMem hr]; dsimp only
      rw [hφ_zero r ((not_lt.mp hr).trans hδ_pos.le), zero_smul]
  refine hsplit.trans
    ((setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).trans (horth A hA_cd))
  have hr_pos : 0 < r := hr; change φ r * I r = deriv A (r ^ 2) * r * I r
  rw [(hA_deriv (r ^ 2)).deriv]; dsimp only [ψ]
  rw [Real.sqrt_sq hr_pos.le, div_mul_cancel₀ _ hr_pos.ne']

/-- Almost-everywhere vanishing of the rotational level-set integral over $r > 0$, deduced via
coarea disintegration and test-kernel density. -/
theorem ae_setIntegral_twoPointRotFiberIntegrand_eq_zero {γ : ℝ → E2}
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) (hγ2 : CDiff 2 γ) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ p in twoPointLevelSet γ r, twoPointRotFiberIntegrand γ p ∂μHE[1]) = 0 :=
  ae_eq_zero_on_Ioi_of_integral_deriv_sq_mul_eq_zero
    (coarea_fiber_integrable hγ (continuous_rotNum hγ.contDiff hγ.deriv_ne_zero)
      (continuous_const.mul (hγ.contDiff.continuous.comp (proj_cont 0)).norm)
      (rotNum_bound hγ.deriv_ne_zero)).2
    (fun _ hA ↦ coarea_twoPointRot_eq_zero hA hγ hγ2)

/-- Almost-everywhere vanishing of the translational level-set integral over $r > 0$, deduced via
coarea disintegration and test-kernel density. -/
theorem ae_setIntegral_twoPointTransFiberIntegrand_eq_zero {γ : ℝ → E2}
    (hγ : Calculus.IsRegularSimpleClosedCurve γ 1) (hγ2 : CDiff 2 γ) (v₀ : E2) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ p in twoPointLevelSet γ r, twoPointTransFiberIntegrand γ v₀ p ∂μHE[1]) = 0 :=
  ae_eq_zero_on_Ioi_of_integral_deriv_sq_mul_eq_zero
    (coarea_fiber_integrable hγ (continuous_transNum hγ.contDiff hγ.deriv_ne_zero v₀)
      continuous_const (transNum_bound hγ.deriv_ne_zero v₀)).2
    (fun _ hA ↦ coarea_twoPointTrans_eq_zero hA hγ hγ2 v₀)

end CoareaDisintegration

end Papers.arxiv_2501_15342
