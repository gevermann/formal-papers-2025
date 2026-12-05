module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12257.ThresholdGeometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Separation.InvFunOn

/-!
# Behavioral-Feedback SIR Model: Threshold Slice Map, Inverse, and Smooth Extension

Formalization of the threshold slice map `θ(x) = ψ(x, yBar)` (`\eqref{eq:theta}`), its strict
monotonicity (`\eqref{eq:theta-der}`), its `C¹` inverse `θ⁻¹`, the open extension domain `Ω₊`,
and the smooth extension `hitExt = θ⁻¹ ∘ ψ` supporting Lemma 6 in Section 3
of Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise,
*Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`), proved
directly under standard Lean axioms.

## Main declarations

* **Threshold slice map `θ`**: `thetaFn` (`thetaFn_def`), `continuousOn_thetaFn`,
  `hasDerivWithinAt_thetaFn`, `hasDerivAt_thetaFn`, `thetaFn_deriv_pos`, `strictMonoOn_thetaFn`,
  `image_thetaFn_Ioo`.
* **Inverse slice map `θ⁻¹`**: `thetaInv` (`thetaInv_def`), `thetaInv_mem_Ioo`,
  `thetaFn_thetaInv`, `thetaInv_thetaFn`, `strictMonoOn_thetaInv`, `continuousOn_thetaInv`,
  `hasDerivAt_thetaInv`, `contDiffOn_thetaInv`.
* **Open extension domain `Ω₊` and smooth extension `θ⁻¹ ∘ ψ`**: `omegaPlus` (`omegaPlus_def`,
  `mem_omegaPlus_iff`, `omegaPlus_subset_Ioo_prod_univ`, `isOpen_omegaPlus`), `hitExt`
  (`hitExt_def`), `contDiffOn_hitExt`, `hasFDerivAt_hitExt`, `partialFst_hitExt`,
  `partialSnd_hitExt`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 3 (`sec:threshold`), Lemma 6 (`\label{lemma:h}`,
  `\eqref{eq:theta}`–`\eqref{eq:theta-der}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2509_12257

/-! ### Threshold Slice Map `θ`, Inverse `θ⁻¹`, and Open Extension `hitExt` -/

section ThresholdSlice

/-- Auxiliary slice function `θ(x) = ψ(x, yBar)` along the threshold level `yBar`
(`\eqref{eq:theta}`). -/
def thetaFn (b : ℝ → ℝ) (a γ yBar x : ℝ) : ℝ :=
  psiFn b a γ (x, yBar)

/-- Defining equality for `thetaFn`. -/
theorem thetaFn_def (b : ℝ → ℝ) (a γ yBar x : ℝ) :
    thetaFn b a γ yBar x = psiFn b a γ (x, yBar) := rfl

/-- Continuity of `thetaFn b a γ yBar` on `(0, 1]`. -/
theorem continuousOn_thetaFn {b : ℝ → ℝ} {a γ yBar : ℝ}
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (thetaFn b a γ yBar) (Ioc 0 1) :=
  (continuousOn_psiFn hb_pos hb_cont).comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx ↦ ⟨hx, mem_univ _⟩

/-- Derivative of `thetaFn` within `(0, 1]` at every `x ∈ (0, 1]` (`\eqref{eq:theta-der}`). -/
theorem hasDerivWithinAt_thetaFn {b : ℝ → ℝ} {a γ yBar x : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) (hx : x ∈ Ioc 0 1) :
    HasDerivWithinAt (thetaFn b a γ yBar)
      (Real.exp (-gFn b a γ x) * rho b a γ (x, yBar)) (Ioc 0 1) x := by
  have hpsi := hasFDerivWithinAt_psiFn (a := a) (γ := γ) hb_pos hb_cont
    (p := (x, yBar)) ⟨hx, mem_univ _⟩
  have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (s, yBar)) (1, 0) (Ioc 0 1) x :=
    (hasDerivAt_id' x).hasDerivWithinAt.prodMk (hasDerivWithinAt_const x (Ioc 0 1) yBar)
  have hmap : MapsTo (fun s : ℝ ↦ (s, yBar)) (Ioc 0 1) (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    fun _ hs ↦ ⟨hs, mem_univ _⟩
  refine (hpsi.comp_hasDerivWithinAt x hcurve hmap).congr_deriv ?_
  simp [smul_eq_mul]

/-- Interior derivative of `thetaFn` on `(0, 1)`. -/
theorem hasDerivAt_thetaFn {b : ℝ → ℝ} {a γ yBar x : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (thetaFn b a γ yBar)
      (Real.exp (-gFn b a γ x) * rho b a γ (x, yBar)) x :=
  (hasDerivWithinAt_thetaFn hb_pos hb_cont (Ioo_subset_Ioc_self hx)).hasDerivAt
    (Ioc_mem_nhds hx.1 hx.2)

/-- Strict positivity of `thetaFn`'s derivative on `(xBar b a γ yBar, 1)`
(`\eqref{eq:theta-der}`). -/
theorem thetaFn_deriv_pos {b : ℝ → ℝ} {a γ yBar x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) (hx : x ∈ Ioo (xBar b a γ yBar) 1) :
    0 < Real.exp (-gFn b a γ x) * rho b a γ (x, yBar) := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨(hxBar_ioo.1.trans hx.1).le, hx.2.le⟩
  have hR1 : 1 < reproNum b a γ (x, yBar) :=
    (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hx_icc).mpr hx.1
  have hrho_pos : 0 < rho b a γ (x, yBar) := (rho_pos_iff (zero_lt_one.trans hR1)).mpr hR1
  exact mul_pos (Real.exp_pos _) hrho_pos

/-- `thetaFn b a γ yBar` is strictly increasing on `[xBar b a γ yBar, 1]`. -/
theorem strictMonoOn_thetaFn {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    StrictMonoOn (thetaFn b a γ yBar) (Icc (xBar b a γ yBar) 1) := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hsub : Icc (xBar b a γ yBar) 1 ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hxBar_ioo.1.trans_le hx.1, hx.2⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (xBar b a γ yBar) 1)
    ((continuousOn_thetaFn hb_pos hb_cont).mono hsub)
    (f' := fun x ↦ Real.exp (-gFn b a γ x) * rho b a γ (x, yBar)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_thetaFn hb_pos hb_cont ⟨hxBar_ioo.1.trans hx.1, hx.2⟩).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact thetaFn_deriv_pos ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hx

/-- Image of `(xBar b a γ yBar, 1)` under `thetaFn b a γ yBar` is
`(thetaFn xBar, thetaFn 1)`. -/
theorem image_thetaFn_Ioo {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    thetaFn b a γ yBar '' Ioo (xBar b a γ yBar) 1 =
      Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1) := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hxBar_lt : xBar b a γ yBar ≤ 1 := hxBar_ioo.2.le.trans (by linarith [hyBar.1])
  have hsub : Icc (xBar b a γ yBar) 1 ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hxBar_ioo.1.trans_le hx.1, hx.2⟩
  exact ((continuousOn_thetaFn hb_pos hb_cont).mono hsub).image_Ioo_of_strictMonoOn hxBar_lt
    (strictMonoOn_thetaFn ha hγ hb_pos hb_mono hb_cont hyBar hR_gt)

/-- Inverse `θ⁻¹` of `thetaFn b a γ yBar` on `(xBar b a γ yBar, 1)`. -/
def thetaInv (b : ℝ → ℝ) (a γ yBar z : ℝ) : ℝ :=
  Function.invFunOn (thetaFn b a γ yBar) (Ioo (xBar b a γ yBar) 1) z

/-- Defining equality for `thetaInv`. -/
theorem thetaInv_def (b : ℝ → ℝ) (a γ yBar z : ℝ) :
    thetaInv b a γ yBar z = Function.invFunOn (thetaFn b a γ yBar) (Ioo (xBar b a γ yBar) 1) z :=
  rfl

/-- For `z ∈ (θ(xBar), θ(1))`, `thetaInv b a γ yBar z ∈ (xBar, 1)`. -/
theorem thetaInv_mem_Ioo {b : ℝ → ℝ} {a γ yBar z : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    (hz : z ∈ Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1)) :
    thetaInv b a γ yBar z ∈ Ioo (xBar b a γ yBar) 1 := by
  rw [← image_thetaFn_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt] at hz
  exact Function.invFunOn_mem hz

/-- Right-inverse property `θ(θ⁻¹(z)) = z` on `(θ(xBar), θ(1))`. -/
theorem thetaFn_thetaInv {b : ℝ → ℝ} {a γ yBar z : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    (hz : z ∈ Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1)) :
    thetaFn b a γ yBar (thetaInv b a γ yBar z) = z := by
  rw [← image_thetaFn_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt] at hz
  exact Function.invFunOn_eq hz

/-- Left-inverse property `θ⁻¹(θ(x)) = x` on `(xBar, 1)`. -/
theorem thetaInv_thetaFn {b : ℝ → ℝ} {a γ yBar x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) (hx : x ∈ Ioo (xBar b a γ yBar) 1) :
    thetaInv b a γ yBar (thetaFn b a γ yBar x) = x :=
  ((strictMonoOn_thetaFn ha hγ hb_pos hb_mono hb_cont hyBar hR_gt).mono
    Ioo_subset_Icc_self).injOn.leftInvOn_invFunOn hx

/-- `thetaInv b a γ yBar` is strictly increasing on `(θ(xBar), θ(1))`. -/
theorem strictMonoOn_thetaInv {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    StrictMonoOn (thetaInv b a γ yBar)
      (Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  by_contra hle
  have h1 := thetaInv_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz₁
  have h2 := thetaInv_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz₂
  have hmono := ((strictMonoOn_thetaFn ha hγ hb_pos hb_mono hb_cont hyBar hR_gt).mono
    Ioo_subset_Icc_self).monotoneOn h2 h1 (not_lt.mp hle)
  rw [thetaFn_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz₂,
    thetaFn_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz₁] at hmono
  exact hlt.not_ge hmono

/-- `thetaInv b a γ yBar` is continuous on `(θ(xBar), θ(1))`. -/
theorem continuousOn_thetaInv {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    ContinuousOn (thetaInv b a γ yBar)
      (Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1)) := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hsub : Icc (xBar b a γ yBar) 1 ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hxBar_ioo.1.trans_le hx.1, hx.2⟩
  have hcont := (continuousOn_thetaFn (a := a) (γ := γ) (yBar := yBar) hb_pos hb_cont).mono hsub
  have hstrict := strictMonoOn_thetaFn ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have himg := image_thetaFn_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  change ContinuousOn (Function.invFunOn (thetaFn b a γ yBar) (Ioo (xBar b a γ yBar) 1))
    (Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1))
  rw [← himg]
  refine hcont.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Ioo_subset_Icc_self
    (hstrict.mono Ioo_subset_Icc_self).injOn ?_
  rw [disjoint_left]
  rintro _ ⟨u, ⟨hu_icc, hu_not_ioo⟩, rfl⟩ ⟨v, hv_ioo, hv_eq⟩
  rcases hu_icc.1.eq_or_lt with rfl | hu_gt
  · exact (hstrict (left_mem_Icc.mpr (hu_icc.1.trans hu_icc.2)) (Ioo_subset_Icc_self hv_ioo)
      hv_ioo.1).ne hv_eq.symm
  · have hu1 : u = 1 := le_antisymm hu_icc.2 (not_lt.mp fun h ↦ hu_not_ioo ⟨hu_gt, h⟩)
    subst hu1
    exact (hstrict (Ioo_subset_Icc_self hv_ioo)
      (right_mem_Icc.mpr (hv_ioo.1.le.trans hv_ioo.2.le)) hv_ioo.2).ne hv_eq

/-- Derivative of `thetaInv b a γ yBar` on `(θ(xBar), θ(1))`. -/
theorem hasDerivAt_thetaInv {b : ℝ → ℝ} {a γ yBar z : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    (hz : z ∈ Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1)) :
    HasDerivAt (thetaInv b a γ yBar)
      (Real.exp (gFn b a γ (thetaInv b a γ yBar z)) /
        rho b a γ (thetaInv b a γ yBar z, yBar)) z := by
  have hx := thetaInv_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have htheta_d := hasDerivAt_thetaFn (a := a) (γ := γ) (yBar := yBar) hb_pos hb_cont
    ⟨hxBar_ioo.1.trans hx.1, hx.2⟩
  have hpos := thetaFn_deriv_pos ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hx
  have hcont : ContinuousAt (thetaInv b a γ yBar) z :=
    (continuousOn_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt).continuousAt
      (Ioo_mem_nhds hz.1 hz.2)
  have hfg : ∀ᶠ w in 𝓝 z, thetaFn b a γ yBar (thetaInv b a γ yBar w) = w := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
    exact thetaFn_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hw
  have hres := htheta_d.of_local_left_inverse hcont hpos.ne' hfg
  refine hres.congr_deriv ?_
  rw [mul_inv_rev, ← Real.exp_neg, neg_neg, div_eq_mul_inv, mul_comm]

private lemma continuousOn_rho_Ioo_prod_Ici {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (rho b a γ) (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
  have heq : EqOn (rho b a γ) (fun p : ℝ × ℝ ↦ 1 - γ * (1 + a * p.2) / (p.1 * b p.1))
      (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := fun p _ ↦ rho_eq b a γ p
  refine ContinuousOn.congr ?_ heq
  have hb1 : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1) (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hb_cont.comp continuousOn_fst fun _ hp ↦ Ioo_subset_Icc_self hp.1
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ γ * (1 + a * p.2)) (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul continuousOn_snd))
  exact continuousOn_const.sub (hnum.div (continuousOn_fst.mul hb1) fun _ hp ↦
    (mul_pos hp.1.1 (hb_pos _ (Ioo_subset_Icc_self hp.1))).ne')

/-- `thetaInv b a γ yBar` is `C¹` on `(θ(xBar), θ(1))`. -/
theorem contDiffOn_thetaInv {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    ContDiffOn ℝ 1 (thetaInv b a γ yBar)
      (Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1)) := by
  let J : Set ℝ := Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1)
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ioo]
  refine ⟨fun z hz ↦ (hasDerivAt_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
    hz).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  have hfderiv : EqOn (fderiv ℝ (thetaInv b a γ yBar))
      (fun z ↦ (Real.exp (gFn b a γ (thetaInv b a γ yBar z)) /
        rho b a γ (thetaInv b a γ yBar z, yBar)) • ContinuousLinearMap.id ℝ ℝ) J := by
    intro z hz
    ext
    simpa [smul_eq_mul] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      (hasDerivAt_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz).hasFDerivAt.fderiv
  refine ContinuousOn.congr ?_ hfderiv
  have hinv_cont := continuousOn_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hmaps_ioc : MapsTo (thetaInv b a γ yBar) J (Ioc 0 1) := fun z hz ↦
    let hx := thetaInv_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz
    ⟨hxBar_ioo.1.trans hx.1, hx.2.le⟩
  have hmaps_prod : MapsTo (fun z ↦ (thetaInv b a γ yBar z, yBar)) J
      (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := fun z hz ↦
    let hx := thetaInv_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz
    ⟨⟨hxBar_ioo.1.trans hx.1, hx.2⟩, hyBar.1.le⟩
  have hnum : ContinuousOn (fun z ↦ Real.exp (gFn b a γ (thetaInv b a γ yBar z))) J :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_gFn hb_pos hb_cont).comp hinv_cont hmaps_ioc)
  have hden : ContinuousOn (fun z ↦ rho b a γ (thetaInv b a γ yBar z, yBar)) J :=
    (continuousOn_rho_Ioo_prod_Ici hb_pos hb_cont).comp
      (hinv_cont.prodMk continuousOn_const) hmaps_prod
  have hden_ne : ∀ z ∈ J, rho b a γ (thetaInv b a γ yBar z, yBar) ≠ 0 := fun z hz ↦ by
    have hx := thetaInv_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hz
    have hx_icc : thetaInv b a γ yBar z ∈ Icc (0 : ℝ) 1 :=
      ⟨(hxBar_ioo.1.trans hx.1).le, hx.2.le⟩
    have hR1 : 1 < reproNum b a γ (thetaInv b a γ yBar z, yBar) :=
      (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hx_icc).mpr hx.1
    exact ((rho_pos_iff (zero_lt_one.trans hR1)).mpr hR1).ne'
  exact (hnum.div hden hden_ne).smul continuousOn_const

/-- Open extension domain `Ω₊` containing `regionPlus b a γ yBar`, on which `θ⁻¹ ∘ ψ` is `C¹`. -/
def omegaPlus (b : ℝ → ℝ) (a γ yBar : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
    thetaFn b a γ yBar (xBar b a γ yBar) < psiFn b a γ p ∧
      psiFn b a γ p < thetaFn b a γ yBar 1}

/-- Defining equality for `omegaPlus`. -/
theorem omegaPlus_def (b : ℝ → ℝ) (a γ yBar : ℝ) :
    omegaPlus b a γ yBar =
      {p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        thetaFn b a γ yBar (xBar b a γ yBar) < psiFn b a γ p ∧
          psiFn b a γ p < thetaFn b a γ yBar 1} := rfl

/-- Membership characterization for `omegaPlus`. -/
@[simp, grind =]
theorem mem_omegaPlus_iff {b : ℝ → ℝ} {a γ yBar : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaPlus b a γ yBar ↔
      p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
        thetaFn b a γ yBar (xBar b a γ yBar) < psiFn b a γ p ∧
          psiFn b a γ p < thetaFn b a γ yBar 1 :=
  Iff.rfl

/-- Every point of `omegaPlus` lies in `(0, 1) × ℝ`. -/
theorem omegaPlus_subset_Ioo_prod_univ (b : ℝ → ℝ) (a γ yBar : ℝ) :
    omegaPlus b a γ yBar ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
  fun _ hp ↦ hp.1

/-- `omegaPlus b a γ yBar` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_omegaPlus {b : ℝ → ℝ} {a γ yBar : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    IsOpen (omegaPlus b a γ yBar) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hnhds1 : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 p := hopen.mem_nhds hp.1
  have hpsi_cont : ContinuousAt (psiFn b a γ) p :=
    (continuousOn_psiFn hb_pos hb_cont).continuousAt
      (mem_of_superset hnhds1 (prod_mono Ioo_subset_Ioc_self Subset.rfl))
  have hnhds2 : psiFn b a γ ⁻¹'
      Ioo (thetaFn b a γ yBar (xBar b a γ yBar)) (thetaFn b a γ yBar 1) ∈ 𝓝 p :=
    hpsi_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp.2)
  exact Filter.inter_mem hnhds1 hnhds2

/-- Smooth extension `θ⁻¹ ∘ ψ` of `hitSusceptible` on `omegaPlus b a γ yBar`. -/
def hitExt (b : ℝ → ℝ) (a γ yBar : ℝ) (p : ℝ × ℝ) : ℝ :=
  thetaInv b a γ yBar (psiFn b a γ p)

/-- Defining equality for `hitExt`. -/
theorem hitExt_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p : ℝ × ℝ) :
    hitExt b a γ yBar p = thetaInv b a γ yBar (psiFn b a γ p) := rfl

/-- `hitExt b a γ yBar` is `C¹` on `omegaPlus b a γ yBar`. -/
theorem contDiffOn_hitExt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    ContDiffOn ℝ 1 (hitExt b a γ yBar) (omegaPlus b a γ yBar) :=
  (contDiffOn_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt).comp
    ((contDiffOn_psiFn hb_pos hb_cont).mono (omegaPlus_subset_Ioo_prod_univ b a γ yBar))
    fun _ hp ↦ hp.2

/-- Exact Fréchet derivative of `hitExt b a γ yBar` at every `p ∈ omegaPlus b a γ yBar`. -/
theorem hasFDerivAt_hitExt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ omegaPlus b a γ yBar) :
    HasFDerivAt (hitExt b a γ yBar)
      ((rho b a γ p * Real.exp (gFn b a γ (hitExt b a γ yBar p)) /
          (rho b a γ (hitExt b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.exp (gFn b a γ (hitExt b a γ yBar p)) /
          (rho b a γ (hitExt b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  have hpsi := hasFDerivAt_psiFn (a := a) (γ := γ) hb_pos hb_cont hp.1
  have hinv := hasDerivAt_thetaInv ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp.2
  have hcomp := hinv.comp_hasFDerivAt p hpsi
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, hitExt_def]
  rw [Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- First partial derivative of `hitExt` on `omegaPlus`. -/
theorem partialFst_hitExt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ omegaPlus b a γ yBar) :
    partialFst (hitExt b a γ yBar) p =
      rho b a γ p * Real.exp (gFn b a γ (hitExt b a γ yBar p)) /
        (rho b a γ (hitExt b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1)) := by
  rw [(hasFDerivAt_hitExt ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp).partialFst_eq]
  simp

/-- Second partial derivative of `hitExt` on `omegaPlus`. -/
theorem partialSnd_hitExt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ omegaPlus b a γ yBar) :
    partialSnd (hitExt b a γ yBar) p =
      Real.exp (gFn b a γ (hitExt b a γ yBar p)) /
        (rho b a γ (hitExt b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1)) := by
  rw [(hasFDerivAt_hitExt ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp).partialSnd_eq]
  simp

end ThresholdSlice

end Papers.arxiv_2509_12257
