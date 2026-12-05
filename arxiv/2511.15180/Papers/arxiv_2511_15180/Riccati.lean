module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geng Chen, Faris A. El-Katri, Yanbo Hu,
   Yannan Shen, "Singularity formation for the supersonic inward wave of compressible Euler
   equations with radial symmetry", arXiv:2511.15180, https://arxiv.org/abs/2511.15180. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15180.Characteristics
public import Papers.arxiv_2511_15180.Equations

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous, Simplified, and Weighted Riccati Equations

This module formalizes the second half of Section 2 and the dual-weighted
`2`-characteristic transport identity `\eqref{3.22}` from Section 3 of
`arXiv:2511.15180` (`gamma3_Nov12.tex`):

1. **Second-order partial calculus and `C²` radial Euler solutions**: canonical partial
   derivatives `partialR` and `partialT`, `C¹` regularity of first partials, Schwarz symmetry
   $f_{tr} = f_{rt}$ on open domains (`partial_tr_eq_partial_rt_of_contDiffOn`), and
   `IsC2RadialEulerSolutionOn`.
2. **Homogeneous Riccati system (Lemma 2.1)**:
   - `\eqref{beta_eq}`: $\partial_1 \beta = -\frac{1+\gamma}{4}\beta^2 -
     \frac{3-\gamma}{4}\alpha\beta + A_1\alpha - B_1\beta$,
   - `\eqref{alphacd1}`: $\partial_2 \alpha = -\frac{\gamma+1}{4}\alpha^2 -
     \frac{3-\gamma}{4}\alpha\beta + A_2\beta - B_2\alpha$,
   derived directly from `IsC2RadialEulerSolutionOn` and mixed-partial symmetry.
3. **Simplified Riccati system (`\eqref{2.6}`)**:
   - $\partial_1 \beta = -\frac{\gamma+1}{4}\beta^2 + \frac{\gamma-3}{4}\alpha\beta +
     A_1(\alpha - \beta) + \frac{(\gamma-3)m u^2 h^2}{r c_1^2 c_2}\beta$,
   - $\partial_2 \alpha = -\frac{\gamma+1}{4}\alpha^2 + \frac{\gamma-3}{4}\alpha\beta +
     A_2(\beta - \alpha) + \frac{(\gamma-3)m u^2 h^2}{r c_2^2 c_1}\alpha$.
4. **Weighted Riccati system (`\eqref{a4}`) and dual-weighted transport (`\eqref{3.22}`)**:
   - $\partial_1 \tilde{\beta}$ and $\partial_2 \tilde{\alpha}$ in decoupled leading quadratic
     form, and $\partial_2\bigl(h^{-\frac{\gamma+1}{2(\gamma-1)}} \tilde{\alpha}\bigr)$.

## Main declarations

- `Papers.arxiv_2511_15180.partialR`, `Papers.arxiv_2511_15180.partialT`,
  `Papers.arxiv_2511_15180.hasDerivAt_partials_of_contDiffOn`,
  `Papers.arxiv_2511_15180.partial_tr_eq_partial_rt_of_contDiffOn`
- `Papers.arxiv_2511_15180.IsC2RadialEulerSolutionOn`,
  `Papers.arxiv_2511_15180.IsC2RadialEulerSolutionOn.toSmooth`
- `Papers.arxiv_2511_15180.charDeriv1_gradBeta_eq`,
  `Papers.arxiv_2511_15180.charDeriv2_gradAlpha_eq`
- `Papers.arxiv_2511_15180.charDeriv1_gradBeta_simplified`,
  `Papers.arxiv_2511_15180.charDeriv2_gradAlpha_simplified`
- `Papers.arxiv_2511_15180.charDeriv1_weightedBeta_eq`,
  `Papers.arxiv_2511_15180.charDeriv2_weightedAlpha_eq`,
  `Papers.arxiv_2511_15180.charDeriv2_dualWeightedAlpha_eq`

## Source correspondence

- `arXiv:2511.15180` (`gamma3_Nov12.tex`):
  - Lemma 2.1 (`\label{lemma_ric}`, `\eqref{beta_eq}`, `\eqref{alphacd1}`):
    `charDeriv1_gradBeta_eq`, `charDeriv2_gradAlpha_eq`.
  - `\eqref{2.6}`: `charDeriv1_gradBeta_simplified`, `charDeriv2_gradAlpha_simplified`.
  - `\eqref{a4}`: `charDeriv1_weightedBeta_eq`, `charDeriv2_weightedAlpha_eq`.
  - `\eqref{3.22}`: `charDeriv2_dualWeightedAlpha_eq`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_15180

@[expose] public section

noncomputable section

open Filter Topology

/-! ### 1. Second-Order Partial Derivatives and `C²` Radial Euler Solutions -/

/-- Spatial partial derivative $\partial_r f(r, t) = \frac{d}{dx}\big|_{x=r} f(x, t)$. -/
def partialR (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun x ↦ f x t) r

/-- Unfolding lemma for `partialR`. -/
theorem partialR_def (f : ℝ → ℝ → ℝ) (r t : ℝ) :
    partialR f r t = deriv (fun x ↦ f x t) r := rfl

/-- Temporal partial derivative $\partial_t f(r, t) = \frac{d}{ds}\big|_{s=t} f(r, s)$. -/
def partialT (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun s ↦ f r s) t

/-- Unfolding lemma for `partialT`. -/
theorem partialT_def (f : ℝ → ℝ → ℝ) (r t : ℝ) :
    partialT f r t = deriv (fun s ↦ f r s) t := rfl

private lemma hasFDerivAt_mk_left (r t : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (x, t))
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) r := by
  simpa only [Prod.mk.eta] using
    (hasDerivAt_id' r).hasFDerivAt.prodMk (hasDerivAt_const r t).hasFDerivAt

private lemma hasFDerivAt_mk_right (r t : ℝ) :
    HasFDerivAt (fun s : ℝ ↦ (r, s))
      ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) t := by
  simpa only [Prod.mk.eta] using
    (hasDerivAt_const t r).hasFDerivAt.prodMk (hasDerivAt_id' t).hasFDerivAt

/-- First-order partial derivative properties at `(r, t) ∈ U` for a `C¹` function `f` on an
open set `U ⊆ ℝ × ℝ`. -/
theorem hasDerivAt_partials_of_contDiffOn {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry f) U)
    {r t : ℝ} (hp : (r, t) ∈ U) :
    HasDerivAt (fun x ↦ f x t) (partialR f r t) r ∧
      HasDerivAt (fun s ↦ f r s) (partialT f r t) t ∧
      HasFDerivAt (Function.uncurry f)
        (partialT f r t • ContinuousLinearMap.snd ℝ ℝ ℝ +
          partialR f r t • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, t) := by
  have hfAt : ContDiffAt ℝ 1 (Function.uncurry f) (r, t) :=
    (hf (r, t) hp).contDiffAt (hU.mem_nhds hp)
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (r, t)) (r, t) :=
    (hfAt.differentiableAt one_ne_zero).hasFDerivAt
  have hdx : HasDerivAt (fun x ↦ f x t) (fderiv ℝ (Function.uncurry f) (r, t) (1, 0)) r := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      zero_smul] using (hF.comp (f := fun x : ℝ ↦ (x, t)) r (hasFDerivAt_mk_left r t)).hasDerivAt
  have hds : HasDerivAt (fun s ↦ f r s) (fderiv ℝ (Function.uncurry f) (r, t) (0, 1)) t := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      zero_smul] using (hF.comp (f := fun s : ℝ ↦ (r, s)) t (hasFDerivAt_mk_right r t)).hasDerivAt
  have hfr_eq : partialR f r t = fderiv ℝ (Function.uncurry f) (r, t) (1, 0) := by
    rw [partialR_def, hdx.deriv]
  have hft_eq : partialT f r t = fderiv ℝ (Function.uncurry f) (r, t) (0, 1) := by
    rw [partialT_def, hds.deriv]
  refine ⟨hfr_eq ▸ hdx, hft_eq ▸ hds, ?_⟩
  convert hF using 1
  ext <;> simp [hfr_eq, hft_eq]

/-- Regularity and mixed-partial symmetry (Schwarz's theorem) for `ContDiffOn ℝ 2` on an open
domain `U ⊆ ℝ × ℝ`: `partialR f` and `partialT f` are `C¹` on `U` and satisfy
`partialT (partialR f) p.1 p.2 = partialR (partialT f) p.1 p.2` at every `p ∈ U`. -/
theorem partial_tr_eq_partial_rt_of_contDiffOn {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) :
    ContDiffOn ℝ 1 (Function.uncurry (partialR f)) U ∧
      ContDiffOn ℝ 1 (Function.uncurry (partialT f)) U ∧
      ∀ p ∈ U, partialT (partialR f) p.1 p.2 = partialR (partialT f) p.1 p.2 := by
  have hDF : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry f)) U := fun p hp ↦
    (((hf p hp).contDiffAt (hU.mem_nhds hp)).fderiv_right le_rfl).contDiffWithinAt
  have hfr_congr : Set.EqOn (Function.uncurry (partialR f))
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) U := by
    intro ⟨r, t⟩ hp
    have hfAt : ContDiffAt ℝ 1 (Function.uncurry f) (r, t) :=
      ((hf.of_le one_le_two) (r, t) hp).contDiffAt (hU.mem_nhds hp)
    have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (r, t)) (r, t) :=
      (hfAt.differentiableAt one_ne_zero).hasFDerivAt
    have hdx' : HasDerivAt (fun x ↦ f x t) (fderiv ℝ (Function.uncurry f) (r, t) (1, 0)) r := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        zero_smul] using (hF.comp (f := fun x : ℝ ↦ (x, t)) r (hasFDerivAt_mk_left r t)).hasDerivAt
    rw [Function.uncurry_apply_pair, partialR_def, hdx'.deriv]
  have hft_congr : Set.EqOn (Function.uncurry (partialT f))
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) U := by
    intro ⟨r, t⟩ hp
    have hfAt : ContDiffAt ℝ 1 (Function.uncurry f) (r, t) :=
      ((hf.of_le one_le_two) (r, t) hp).contDiffAt (hU.mem_nhds hp)
    have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (r, t)) (r, t) :=
      (hfAt.differentiableAt one_ne_zero).hasFDerivAt
    have hds' : HasDerivAt (fun s ↦ f r s) (fderiv ℝ (Function.uncurry f) (r, t) (0, 1)) t := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        zero_smul] using (hF.comp (f := fun s : ℝ ↦ (r, s)) t (hasFDerivAt_mk_right r t)).hasDerivAt
    rw [Function.uncurry_apply_pair, partialT_def, hds'.deriv]
  refine ⟨(hDF.clm_apply contDiffOn_const).congr hfr_congr,
    (hDF.clm_apply contDiffOn_const).congr hft_congr, ?_⟩
  intro ⟨r, t⟩ hp
  have hfAt : ContDiffAt ℝ 2 (Function.uncurry f) (r, t) :=
    (hf (r, t) hp).contDiffAt (hU.mem_nhds hp)
  have hDFAt : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry f)) (r, t) :=
    hfAt.fderiv_right le_rfl
  set D2F := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (r, t)
  have hD2F : HasFDerivAt (fderiv ℝ (Function.uncurry f)) D2F (r, t) :=
    (hDFAt.differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : D2F (0, 1) (1, 0) = D2F (1, 0) (0, 1) :=
    (hfAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hs_df : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry f) (r, s) (1, 0))
      (D2F (0, 1) (1, 0)) t := by
    have hcomp := (hD2F.comp (f := fun s : ℝ ↦ (r, s)) t (hasFDerivAt_mk_right r t)).hasDerivAt
    let hev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hcomp2 := hev.hasFDerivAt.comp_hasDerivAt t hcomp
    simpa only [hev, Function.comp_def, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul] using hcomp2
  have hx_df : HasDerivAt (fun x ↦ fderiv ℝ (Function.uncurry f) (x, t) (0, 1))
      (D2F (1, 0) (0, 1)) r := by
    have hcomp := (hD2F.comp (f := fun x : ℝ ↦ (x, t)) r (hasFDerivAt_mk_left r t)).hasDerivAt
    let hev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    have hcomp2 := hev.hasFDerivAt.comp_hasDerivAt r hcomp
    simpa only [hev, Function.comp_def, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul] using hcomp2
  have hev_s : (fun s ↦ partialR f r s) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (Function.uncurry f) (r, s) (1, 0) := by
    have hs_cont : ContinuousAt (fun s : ℝ ↦ (r, s)) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hs_cont.preimage_mem_nhds (hU.mem_nhds hp)] with s hs
    exact hfr_congr hs
  have hev_x : (fun x ↦ partialT f x t) =ᶠ[𝓝 r]
      fun x ↦ fderiv ℝ (Function.uncurry f) (x, t) (0, 1) := by
    have hx_cont : ContinuousAt (fun x : ℝ ↦ (x, t)) r :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hx_cont.preimage_mem_nhds (hU.mem_nhds hp)] with x hx
    exact hft_congr hx
  have hfrt_eq : partialT (partialR f) r t = D2F (0, 1) (1, 0) := by
    rw [partialT_def, (hs_df.congr_of_eventuallyEq hev_s).deriv]
  have hftr_eq : partialR (partialT f) r t = D2F (1, 0) (0, 1) := by
    rw [partialR_def, (hx_df.congr_of_eventuallyEq hev_x).deriv]
  rw [hfrt_eq, hftr_eq, hsymm]

/-- Smooth (`C²`) radial compressible Euler solution predicate on `U ⊆ ℝ × ℝ` in sound-speed and
velocity variables `(h, u)`. -/
def IsC2RadialEulerSolutionOn (m : ℕ) (γ : ℝ) (U : Set (ℝ × ℝ)) (h u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry h) U ∧
    ContDiffOn ℝ 2 (Function.uncurry u) U ∧
    IsSmoothRadialEulerSolutionOn m γ U h u
      (partialT h) (partialR h) (partialT u) (partialR u)

/-- Unfolding lemma for `IsC2RadialEulerSolutionOn`. -/
theorem isC2RadialEulerSolutionOn_iff {m : ℕ} {γ : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ} :
    IsC2RadialEulerSolutionOn m γ U h u ↔
      ContDiffOn ℝ 2 (Function.uncurry h) U ∧
        ContDiffOn ℝ 2 (Function.uncurry u) U ∧
        IsSmoothRadialEulerSolutionOn m γ U h u
          (partialT h) (partialR h) (partialT u) (partialR u) :=
  Iff.rfl

/-- Extract the underlying first-order smooth solution predicate from `IsC2RadialEulerSolutionOn`.
-/
theorem IsC2RadialEulerSolutionOn.toSmooth
    {m : ℕ} {γ : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hsol : IsC2RadialEulerSolutionOn m γ U h u) :
    IsSmoothRadialEulerSolutionOn m γ U h u
      (partialT h) (partialR h) (partialT u) (partialR u) :=
  hsol.2.2

private lemma c2_partials_at {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) {r t : ℝ} (hp : (r, t) ∈ U) :
    HasDerivAt (fun x ↦ f x t) (partialR f r t) r ∧
      HasDerivAt (fun s ↦ f r s) (partialT f r t) t ∧
      HasDerivAt (fun x ↦ partialR f x t) (partialR (partialR f) r t) r ∧
      HasDerivAt (fun s ↦ partialR f r s) (partialT (partialR f) r t) t ∧
      HasDerivAt (fun x ↦ partialT f x t) (partialR (partialT f) r t) r ∧
      partialT (partialR f) r t = partialR (partialT f) r t := by
  obtain ⟨hfrC1, hftC1, hsymm⟩ := partial_tr_eq_partial_rt_of_contDiffOn hU hf
  have hf1 := hasDerivAt_partials_of_contDiffOn hU (hf.of_le one_le_two) hp
  have hfr1 := hasDerivAt_partials_of_contDiffOn hU hfrC1 hp
  have hft1 := hasDerivAt_partials_of_contDiffOn hU hftC1 hp
  exact ⟨hf1.1, hf1.2.1, hfr1.1, hfr1.2.1, hft1.1, hsymm (r, t) hp⟩

/-! ### 2. Homogeneous Riccati System (Lemma 2.1) -/

private lemma differentiated_radial_euler_partials {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)}
    {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u) (hp : (r, t) ∈ U) :
    partialR (partialT h) r t +
        (partialR u r t * partialR h r t + u r t * partialR (partialR h) r t) +
        ((γ - 1) / 2) *
          (partialR h r t * (partialR u r t + (m : ℝ) / r * u r t) +
            h r t * (partialR (partialR u) r t +
              (m : ℝ) * (partialR u r t * r - u r t) / r ^ 2)) = 0 ∧
      partialR (partialT u) r t +
        (partialR u r t * partialR u r t + u r t * partialR (partialR u) r t) +
        (2 / (γ - 1)) *
          (partialR h r t * partialR h r t + h r t * partialR (partialR h) r t) = 0 := by
  have ⟨hhC2, huC2, hsm⟩ := hsol
  obtain ⟨hr_pos, _, _, _, _, _, _, _⟩ := hsm (r, t) hp
  obtain ⟨hh_dx, _, hhr_dx, _, hht_dx, _⟩ := c2_partials_at hU hhC2 hp
  obtain ⟨hu_dx, _, hur_dx, _, hut_dx, _⟩ := c2_partials_at hU huC2 hp
  have hx_cont : ContinuousAt (fun x : ℝ ↦ (x, t)) r :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hnhds : ∀ᶠ x in 𝓝 r, (x, t) ∈ U := hx_cont.preimage_mem_nhds (hU.mem_nhds hp)
  have hres1 :
      (fun x ↦ partialT h x t + u x t * partialR h x t +
        ((γ - 1) / 2) * h x t * (partialR u x t + (m : ℝ) / x * u x t)) =ᶠ[𝓝 r]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with x hx
    have hmass := (hsm (x, t) hx).2.2.2.2.2.2.1
    rw [CompressibleEuler.radialSoundSpeedResidual_def] at hmass
    exact hmass
  have hres2 :
      (fun x ↦ partialT u x t + u x t * partialR u x t +
        (2 / (γ - 1)) * h x t * partialR h x t) =ᶠ[𝓝 r]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with x hx
    exact (hsm (x, t) hx).2.2.2.2.2.2.2
  have hinv_dx : HasDerivAt (fun x : ℝ ↦ (m : ℝ) / x) (-((m : ℝ) / r ^ 2)) r := by
    convert ((hasDerivAt_id' r).inv hr_pos.ne').const_mul (m : ℝ) using 1
    · ext x
      simp [div_eq_mul_inv]
    · ring
  have hterm1 : HasDerivAt
      (fun x ↦ partialT h x t + u x t * partialR h x t +
        ((γ - 1) / 2) * h x t * (partialR u x t + (m : ℝ) / x * u x t))
      (partialR (partialT h) r t +
        (partialR u r t * partialR h r t + u r t * partialR (partialR h) r t) +
        ((γ - 1) / 2) *
          (partialR h r t * (partialR u r t + (m : ℝ) / r * u r t) +
            h r t * (partialR (partialR u) r t +
              (m : ℝ) * (partialR u r t * r - u r t) / r ^ 2))) r := by
    have hd_prod1 := hu_dx.mul hhr_dx
    have hd_div := hinv_dx.mul hu_dx
    have hd_inner := hur_dx.add hd_div
    have hd_prod2 := (hh_dx.const_mul ((γ - 1) / 2)).mul hd_inner
    convert (hht_dx.add hd_prod1).add hd_prod2 using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp [hr_pos.ne']
    ring
  have hterm2 : HasDerivAt
      (fun x ↦ partialT u x t + u x t * partialR u x t +
        (2 / (γ - 1)) * h x t * partialR h x t)
      (partialR (partialT u) r t +
        (partialR u r t * partialR u r t + u r t * partialR (partialR u) r t) +
        (2 / (γ - 1)) *
          (partialR h r t * partialR h r t + h r t * partialR (partialR h) r t)) r := by
    have hd_prod1 := hu_dx.mul hur_dx
    have hd_prod2 := (hh_dx.const_mul (2 / (γ - 1))).mul hhr_dx
    convert (hut_dx.add hd_prod1).add hd_prod2 using 1
    ring
  refine ⟨?_, ?_⟩
  · have h0 := (hterm1.congr_of_eventuallyEq hres1.symm).deriv
    rw [deriv_const] at h0
    exact h0.symm
  · have h0 := (hterm2.congr_of_eventuallyEq hres2.symm).deriv
    rw [deriv_const] at h0
    exact h0.symm

/-- **Lemma 2.1 (`\label{lemma_ric}`, `\eqref{beta_eq}`)**: For a `C²` smooth solution `(h, u)` of
the radially symmetric compressible Euler system on an open domain `U ⊆ ℝ × ℝ` with `γ ≠ 1`, at
any point `(r, t) ∈ U` where `c₁ ≠ 0` and `c₂ ≠ 0`, the gradient variable
$\beta = u_r - \frac{2}{\gamma - 1} h_r - \frac{m h u}{r c_1}$ satisfies the Riccati equation
$\partial_1 \beta = -\frac{1+\gamma}{4}\beta^2 - \frac{3-\gamma}{4}\alpha\beta + A_1\alpha -
B_1\beta$. -/
theorem charDeriv1_gradBeta_eq {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hγ : γ ≠ 1) (hp : (r, t) ∈ U)
    (hc1 : charSpeed1 (u r t) (h r t) ≠ 0) (hc2 : charSpeed2 (u r t) (h r t) ≠ 0) :
    let hr := partialR h r t
    let ur := partialR u r t
    let βfn := fun x s ↦ gradBeta m γ x (h x s) (u x s) (partialR h x s) (partialR u x s)
    let α := gradAlpha m γ r (h r t) (u r t) hr ur
    let β := gradBeta m γ r (h r t) (u r t) hr ur
    charDeriv1 (u r t) (h r t) (partialT βfn r t) (partialR βfn r t) =
      -((1 + γ) / 4) * β ^ 2 - ((3 - γ) / 4) * α * β +
        riccatiCoeffA1 m γ r (h r t) (u r t) * α -
        riccatiCoeffB1 m γ r (h r t) (u r t) * β := by
  intro hr ur βfn α β
  let ht := partialT h r t
  let ut := partialT u r t
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  have ⟨hhC2, huC2, hsm⟩ := hsol
  obtain ⟨hr_pos, _, _, _, _, _, hmass0, hmom0⟩ := hsm (r, t) hp
  rw [CompressibleEuler.radialSoundSpeedResidual_def] at hmass0
  obtain ⟨hdiff1, hdiff2⟩ := differentiated_radial_euler_partials hU hsol hp
  obtain ⟨hh_dx, hh_ds, hhr_dx, hhr_ds, _, hsym_h'⟩ := c2_partials_at hU hhC2 hp
  obtain ⟨hu_dx, hu_ds, hur_dx, hur_ds, _, hsym_u'⟩ := c2_partials_at hU huC2 hp
  have hc1' : u r t - h r t ≠ 0 := by simpa only [charSpeed1_def] using hc1
  have hc2' : u r t + h r t ≠ 0 := by simpa only [charSpeed2_def] using hc2
  have hden_x : r * (u r t - h r t) ≠ 0 := mul_ne_zero hr_pos.ne' hc1'
  have hβ_dx : HasDerivAt (fun x ↦ βfn x t)
      (partialR (partialR u) r t - (2 / (γ - 1)) * partialR (partialR h) r t -
        (((m : ℝ) * (hr * u r t + h r t * ur)) * (r * (u r t - h r t)) -
          ((m : ℝ) * h r t * u r t) * ((u r t - h r t) + r * (ur - hr))) /
          (r * (u r t - h r t)) ^ 2) r := by
    have hnum := ((hh_dx.const_mul (m : ℝ)).mul hu_dx)
    have hden := (hasDerivAt_id' r).mul (hu_dx.sub hh_dx)
    have hquot := hnum.div hden hden_x
    convert (hur_dx.sub (hhr_dx.const_mul (2 / (γ - 1)))).sub hquot using 1
    · rfl
    · simp only [Pi.mul_apply, Pi.sub_apply]
      dsimp only [hr, ur]
      ring
  have hβ_ds : HasDerivAt (fun s ↦ βfn r s)
      (partialT (partialR u) r t - (2 / (γ - 1)) * partialT (partialR h) r t -
        (((m : ℝ) * (ht * u r t + h r t * ut)) * (r * (u r t - h r t)) -
          ((m : ℝ) * h r t * u r t) * (r * (ut - ht))) /
          (r * (u r t - h r t)) ^ 2) t := by
    have hnum := ((hh_ds.const_mul (m : ℝ)).mul hu_ds)
    have hden := (hu_ds.sub hh_ds).const_mul r
    have hquot := hnum.div hden hden_x
    convert (hur_ds.sub (hhr_ds.const_mul (2 / (γ - 1)))).sub hquot using 1
    · rfl
    · simp only [Pi.mul_apply, Pi.sub_apply]
      dsimp only [ht, ut]
      ring
  have hβr_eq : partialR βfn r t =
      partialR (partialR u) r t - (2 / (γ - 1)) * partialR (partialR h) r t -
        (((m : ℝ) * (hr * u r t + h r t * ur)) * (r * (u r t - h r t)) -
          ((m : ℝ) * h r t * u r t) * ((u r t - h r t) + r * (ur - hr))) /
          (r * (u r t - h r t)) ^ 2 := by
    rw [partialR_def, hβ_dx.deriv]
  have hβt_eq : partialT βfn r t =
      partialT (partialR u) r t - (2 / (γ - 1)) * partialT (partialR h) r t -
        (((m : ℝ) * (ht * u r t + h r t * ut)) * (r * (u r t - h r t)) -
          ((m : ℝ) * h r t * u r t) * (r * (ut - ht))) /
          (r * (u r t - h r t)) ^ 2 := by
    rw [partialT_def, hβ_ds.deriv]
  have hht_sol : ht = -(u r t * hr + ((γ - 1) / 2) * h r t * (ur + (m : ℝ) / r * u r t)) := by
    dsimp only [ht, hr, ur]
    linarith
  have hut_sol : ut = -(u r t * ur + (2 / (γ - 1)) * h r t * hr) := by
    dsimp only [ut, ur, hr]
    linarith
  have hhtr_sol : partialR (partialT h) r t =
      -((ur * hr + u r t * partialR (partialR h) r t) +
        ((γ - 1) / 2) *
          (hr * (ur + (m : ℝ) / r * u r t) +
            h r t * (partialR (partialR u) r t + (m : ℝ) * (ur * r - u r t) / r ^ 2))) := by
    dsimp only [hr, ur] at hdiff1 ⊢
    linarith
  have hutr_sol : partialR (partialT u) r t =
      -((ur * ur + u r t * partialR (partialR u) r t) +
        (2 / (γ - 1)) * (hr * hr + h r t * partialR (partialR h) r t)) := by
    dsimp only [hr, ur] at hdiff2 ⊢
    linarith
  rw [charDeriv1_def, charSpeed1_def, hβt_eq, hβr_eq, hsym_u', hsym_h',
    hhtr_sol, hutr_sol, hht_sol, hut_sol]
  dsimp only [α, β]
  rw [gradAlpha_def, gradBeta_def, riccatiCoeffA1_def, riccatiCoeffB1_def,
    charSpeed1_def, charSpeed2_def]
  field_simp [hγ1, hr_pos.ne', hc1', hc2']
  ring

/-- **Lemma 2.1 (`\label{lemma_ric}`, `\eqref{alphacd1}`)**: For a `C²` smooth solution `(h, u)` of
the radially symmetric compressible Euler system on an open domain `U ⊆ ℝ × ℝ` with `γ ≠ 1`, at
any point `(r, t) ∈ U` where `c₁ ≠ 0` and `c₂ ≠ 0`, the gradient variable
$\alpha = u_r + \frac{2}{\gamma - 1} h_r + \frac{m h u}{r c_2}$ satisfies the Riccati equation
$\partial_2 \alpha = -\frac{\gamma+1}{4}\alpha^2 - \frac{3-\gamma}{4}\alpha\beta + A_2\beta -
B_2\alpha$. -/
theorem charDeriv2_gradAlpha_eq {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hγ : γ ≠ 1) (hp : (r, t) ∈ U)
    (hc1 : charSpeed1 (u r t) (h r t) ≠ 0) (hc2 : charSpeed2 (u r t) (h r t) ≠ 0) :
    let hr := partialR h r t
    let ur := partialR u r t
    let αfn := fun x s ↦ gradAlpha m γ x (h x s) (u x s) (partialR h x s) (partialR u x s)
    let α := gradAlpha m γ r (h r t) (u r t) hr ur
    let β := gradBeta m γ r (h r t) (u r t) hr ur
    charDeriv2 (u r t) (h r t) (partialT αfn r t) (partialR αfn r t) =
      -((γ + 1) / 4) * α ^ 2 - ((3 - γ) / 4) * α * β +
        riccatiCoeffA2 m γ r (h r t) (u r t) * β -
        riccatiCoeffB2 m γ r (h r t) (u r t) * α := by
  intro hr ur αfn α β
  let ht := partialT h r t
  let ut := partialT u r t
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  have ⟨hhC2, huC2, hsm⟩ := hsol
  obtain ⟨hr_pos, _, _, _, _, _, hmass0, hmom0⟩ := hsm (r, t) hp
  rw [CompressibleEuler.radialSoundSpeedResidual_def] at hmass0
  obtain ⟨hdiff1, hdiff2⟩ := differentiated_radial_euler_partials hU hsol hp
  obtain ⟨hh_dx, hh_ds, hhr_dx, hhr_ds, _, hsym_h'⟩ := c2_partials_at hU hhC2 hp
  obtain ⟨hu_dx, hu_ds, hur_dx, hur_ds, _, hsym_u'⟩ := c2_partials_at hU huC2 hp
  have hc1' : u r t - h r t ≠ 0 := by simpa only [charSpeed1_def] using hc1
  have hc2' : u r t + h r t ≠ 0 := by simpa only [charSpeed2_def] using hc2
  have hden_x : r * (u r t + h r t) ≠ 0 := mul_ne_zero hr_pos.ne' hc2'
  have hα_dx : HasDerivAt (fun x ↦ αfn x t)
      (partialR (partialR u) r t + (2 / (γ - 1)) * partialR (partialR h) r t +
        (((m : ℝ) * (hr * u r t + h r t * ur)) * (r * (u r t + h r t)) -
          ((m : ℝ) * h r t * u r t) * ((u r t + h r t) + r * (ur + hr))) /
          (r * (u r t + h r t)) ^ 2) r := by
    have hnum := ((hh_dx.const_mul (m : ℝ)).mul hu_dx)
    have hden := (hasDerivAt_id' r).mul (hu_dx.add hh_dx)
    have hquot := hnum.div hden hden_x
    convert (hur_dx.add (hhr_dx.const_mul (2 / (γ - 1)))).add hquot using 1
    · rfl
    · simp only [Pi.mul_apply, Pi.add_apply]
      dsimp only [hr, ur]
      ring
  have hα_ds : HasDerivAt (fun s ↦ αfn r s)
      (partialT (partialR u) r t + (2 / (γ - 1)) * partialT (partialR h) r t +
        (((m : ℝ) * (ht * u r t + h r t * ut)) * (r * (u r t + h r t)) -
          ((m : ℝ) * h r t * u r t) * (r * (ut + ht))) /
          (r * (u r t + h r t)) ^ 2) t := by
    have hnum := ((hh_ds.const_mul (m : ℝ)).mul hu_ds)
    have hden := (hu_ds.add hh_ds).const_mul r
    have hquot := hnum.div hden hden_x
    convert (hur_ds.add (hhr_ds.const_mul (2 / (γ - 1)))).add hquot using 1
    · rfl
    · simp only [Pi.mul_apply, Pi.add_apply]
      dsimp only [ht, ut]
      ring
  have hαr_eq : partialR αfn r t =
      partialR (partialR u) r t + (2 / (γ - 1)) * partialR (partialR h) r t +
        (((m : ℝ) * (hr * u r t + h r t * ur)) * (r * (u r t + h r t)) -
          ((m : ℝ) * h r t * u r t) * ((u r t + h r t) + r * (ur + hr))) /
          (r * (u r t + h r t)) ^ 2 := by
    rw [partialR_def, hα_dx.deriv]
  have hαt_eq : partialT αfn r t =
      partialT (partialR u) r t + (2 / (γ - 1)) * partialT (partialR h) r t +
        (((m : ℝ) * (ht * u r t + h r t * ut)) * (r * (u r t + h r t)) -
          ((m : ℝ) * h r t * u r t) * (r * (ut + ht))) /
          (r * (u r t + h r t)) ^ 2 := by
    rw [partialT_def, hα_ds.deriv]
  have hht_sol : ht = -(u r t * hr + ((γ - 1) / 2) * h r t * (ur + (m : ℝ) / r * u r t)) := by
    dsimp only [ht, hr, ur]
    linarith
  have hut_sol : ut = -(u r t * ur + (2 / (γ - 1)) * h r t * hr) := by
    dsimp only [ut, ur, hr]
    linarith
  have hhtr_sol : partialR (partialT h) r t =
      -((ur * hr + u r t * partialR (partialR h) r t) +
        ((γ - 1) / 2) *
          (hr * (ur + (m : ℝ) / r * u r t) +
            h r t * (partialR (partialR u) r t + (m : ℝ) * (ur * r - u r t) / r ^ 2))) := by
    dsimp only [hr, ur] at hdiff1 ⊢
    linarith
  have hutr_sol : partialR (partialT u) r t =
      -((ur * ur + u r t * partialR (partialR u) r t) +
        (2 / (γ - 1)) * (hr * hr + h r t * partialR (partialR h) r t)) := by
    dsimp only [hr, ur] at hdiff2 ⊢
    linarith
  rw [charDeriv2_def, charSpeed2_def, hαt_eq, hαr_eq, hsym_u', hsym_h',
    hhtr_sol, hutr_sol, hht_sol, hut_sol]
  dsimp only [α, β]
  rw [gradAlpha_def, gradBeta_def, riccatiCoeffA2_def, riccatiCoeffB2_def,
    charSpeed1_def, charSpeed2_def]
  field_simp [hγ1, hr_pos.ne', hc1', hc2']
  ring

/-! ### 3. Simplified Riccati Equations (`\eqref{2.6}`) -/

/-- **Simplified Riccati equation for $\beta$ (`\eqref{2.6}` first equation)**:
$\partial_1 \beta = -\frac{\gamma+1}{4}\beta^2 + \frac{\gamma-3}{4}\alpha\beta +
A_1(\alpha - \beta) + \frac{(\gamma-3)m u^2 h^2}{r c_1^2 c_2}\beta$. -/
theorem charDeriv1_gradBeta_simplified {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hγ : γ ≠ 1) (hp : (r, t) ∈ U)
    (hc1 : charSpeed1 (u r t) (h r t) ≠ 0) (hc2 : charSpeed2 (u r t) (h r t) ≠ 0) :
    let hr := partialR h r t
    let ur := partialR u r t
    let βfn := fun x s ↦ gradBeta m γ x (h x s) (u x s) (partialR h x s) (partialR u x s)
    let α := gradAlpha m γ r (h r t) (u r t) hr ur
    let β := gradBeta m γ r (h r t) (u r t) hr ur
    charDeriv1 (u r t) (h r t) (partialT βfn r t) (partialR βfn r t) =
      -((γ + 1) / 4) * β ^ 2 + ((γ - 3) / 4) * α * β +
        riccatiCoeffA1 m γ r (h r t) (u r t) * (α - β) +
        ((γ - 3) * (m : ℝ) * u r t ^ 2 * h r t ^ 2) /
          (r * charSpeed1 (u r t) (h r t) ^ 2 * charSpeed2 (u r t) (h r t)) * β := by
  intro hr ur βfn α β
  have hr_pos : 0 < r := (hsol.toSmooth (r, t) hp).1
  have hraw := charDeriv1_gradBeta_eq hU hsol hγ hp hc1 hc2
  have hsub := riccatiCoeffA1_sub_riccatiCoeffB1 (m := m) (γ := γ) hr_pos.ne' hc1 hc2
  dsimp only [βfn, α, β, hr, ur] at hraw ⊢
  rw [hraw]
  have hB1 : riccatiCoeffB1 m γ r (h r t) (u r t) =
      riccatiCoeffA1 m γ r (h r t) (u r t) -
        ((γ - 3) * (m : ℝ) * u r t ^ 2 * h r t ^ 2) /
          (r * charSpeed1 (u r t) (h r t) ^ 2 * charSpeed2 (u r t) (h r t)) := by
    linarith
  rw [hB1]
  ring

/-- **Simplified Riccati equation for $\alpha$ (`\eqref{2.6}` second equation)**:
$\partial_2 \alpha = -\frac{\gamma+1}{4}\alpha^2 + \frac{\gamma-3}{4}\alpha\beta +
A_2(\beta - \alpha) + \frac{(\gamma-3)m u^2 h^2}{r c_2^2 c_1}\alpha$. -/
theorem charDeriv2_gradAlpha_simplified {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hγ : γ ≠ 1) (hp : (r, t) ∈ U)
    (hc1 : charSpeed1 (u r t) (h r t) ≠ 0) (hc2 : charSpeed2 (u r t) (h r t) ≠ 0) :
    let hr := partialR h r t
    let ur := partialR u r t
    let αfn := fun x s ↦ gradAlpha m γ x (h x s) (u x s) (partialR h x s) (partialR u x s)
    let α := gradAlpha m γ r (h r t) (u r t) hr ur
    let β := gradBeta m γ r (h r t) (u r t) hr ur
    charDeriv2 (u r t) (h r t) (partialT αfn r t) (partialR αfn r t) =
      -((γ + 1) / 4) * α ^ 2 + ((γ - 3) / 4) * α * β +
        riccatiCoeffA2 m γ r (h r t) (u r t) * (β - α) +
        ((γ - 3) * (m : ℝ) * u r t ^ 2 * h r t ^ 2) /
          (r * charSpeed2 (u r t) (h r t) ^ 2 * charSpeed1 (u r t) (h r t)) * α := by
  intro hr ur αfn α β
  have hr_pos : 0 < r := (hsol.toSmooth (r, t) hp).1
  have hraw := charDeriv2_gradAlpha_eq hU hsol hγ hp hc1 hc2
  have hsub := riccatiCoeffA2_sub_riccatiCoeffB2 (m := m) (γ := γ) hr_pos.ne' hc1 hc2
  dsimp only [αfn, α, β, hr, ur] at hraw ⊢
  rw [hraw]
  have hB2 : riccatiCoeffB2 m γ r (h r t) (u r t) =
      riccatiCoeffA2 m γ r (h r t) (u r t) -
        ((γ - 3) * (m : ℝ) * u r t ^ 2 * h r t ^ 2) /
          (r * charSpeed2 (u r t) (h r t) ^ 2 * charSpeed1 (u r t) (h r t)) := by
    linarith
  rw [hB2]
  ring

/-! ### 4. Weighted Riccati Equations (`\eqref{a4}`) and Dual-Weighted Transport (`\eqref{3.22}`) -/

private lemma hasDerivAt_weighted_prod {f g : ℝ → ℝ} {f' g' w : ℝ}
    (hf0 : 0 < f w) (hf : HasDerivAt f f' w) (hg : HasDerivAt g g' w) (p : ℝ) :
    HasDerivAt (fun s ↦ f s ^ p * g s)
      (p * f w ^ (p - 1) * f' * g w + f w ^ p * g') w := by
  have hp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hf0.ne')).comp w hf
  convert hp.mul hg using 1 <;> rfl

private lemma c2_euler_partials_at {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u) (hp : (r, t) ∈ U) :
    0 < r ∧ 0 < h r t ∧
      CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r (u r t) (h r t)
        (partialT h r t) (partialR h r t) (partialR u r t) = 0 ∧
      HasDerivAt (fun x ↦ h x t) (partialR h r t) r ∧
      HasDerivAt (fun s ↦ h r s) (partialT h r t) t ∧
      HasDerivAt (fun x ↦ partialR h x t) (partialR (partialR h) r t) r ∧
      HasDerivAt (fun s ↦ partialR h r s) (partialT (partialR h) r t) t ∧
      HasDerivAt (fun x ↦ u x t) (partialR u r t) r ∧
      HasDerivAt (fun s ↦ u r s) (partialT u r t) t ∧
      HasDerivAt (fun x ↦ partialR u x t) (partialR (partialR u) r t) r ∧
      HasDerivAt (fun s ↦ partialR u r s) (partialT (partialR u) r t) t := by
  have ⟨hhC2, huC2, hsm⟩ := hsol
  obtain ⟨hr_pos, hh_pos, _, _, _, _, hmass0, _⟩ := hsm (r, t) hp
  obtain ⟨hh_dx, hh_ds, hhr_dx, hhr_ds, _, _⟩ := c2_partials_at hU hhC2 hp
  obtain ⟨hu_dx, hu_ds, hur_dx, hur_ds, _, _⟩ := c2_partials_at hU huC2 hp
  exact ⟨hr_pos, hh_pos, hmass0, hh_dx, hh_ds, hhr_dx, hhr_ds, hu_dx, hu_ds, hur_dx, hur_ds⟩

/-- **Weighted Riccati equation for $\tilde{\beta}$ (`\eqref{a4}` first equation)**:
$\partial_1 \tilde{\beta} = -\frac{\gamma+1}{4} h^{-\frac{\gamma-3}{2(\gamma-1)}}\tilde{\beta}^2 +
\frac{m c_2}{2 r c_1^2}\bigl(\frac{\gamma-1}{2}u^2 - h^2\bigr)\tilde{\alpha} -
\frac{m[(\gamma-3)u^2 + (u+h)^2]}{2 r c_1}\tilde{\beta}$. -/
theorem charDeriv1_weightedBeta_eq {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hγ : γ ≠ 1) (hp : (r, t) ∈ U)
    (hc1 : charSpeed1 (u r t) (h r t) ≠ 0) (hc2 : charSpeed2 (u r t) (h r t) ≠ 0) :
    let hr := partialR h r t
    let ur := partialR u r t
    let βtildeFn := fun x s ↦
      weightedBeta γ (h x s) (gradBeta m γ x (h x s) (u x s) (partialR h x s) (partialR u x s))
    let αtilde := weightedAlpha γ (h r t) (gradAlpha m γ r (h r t) (u r t) hr ur)
    let βtilde := weightedBeta γ (h r t) (gradBeta m γ r (h r t) (u r t) hr ur)
    charDeriv1 (u r t) (h r t) (partialT βtildeFn r t) (partialR βtildeFn r t) =
      -((γ + 1) / 4) * h r t ^ (-weightExponent γ) * βtilde ^ 2 +
        ((m : ℝ) * charSpeed2 (u r t) (h r t) / (2 * r * charSpeed1 (u r t) (h r t) ^ 2)) *
          (((γ - 1) / 2) * u r t ^ 2 - h r t ^ 2) * αtilde -
        ((m : ℝ) * ((γ - 3) * u r t ^ 2 + (u r t + h r t) ^ 2) /
          (2 * r * charSpeed1 (u r t) (h r t))) * βtilde := by
  intro hr ur βtildeFn αtilde βtilde
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  obtain ⟨hr_pos, hh_pos, hmass0, hh_dx, hh_ds, hhr_dx, hhr_ds, hu_dx, hu_ds, hur_dx, hur_ds⟩ :=
    c2_euler_partials_at hU hsol hp
  set βfn := fun x s ↦ gradBeta m γ x (h x s) (u x s) (partialR h x s) (partialR u x s)
  have hc1' : u r t - h r t ≠ 0 := by simpa only [charSpeed1_def] using hc1
  have hden_x : r * (u r t - h r t) ≠ 0 := mul_ne_zero hr_pos.ne' hc1'
  have hβ_diff_x : DifferentiableAt ℝ (fun x ↦ βfn x t) r := by
    have hnum := ((hh_dx.const_mul (m : ℝ)).mul hu_dx)
    have hden := (hasDerivAt_id' r).mul (hu_dx.sub hh_dx)
    exact ((hur_dx.sub (hhr_dx.const_mul (2 / (γ - 1)))).sub
      (hnum.div hden hden_x)).differentiableAt
  have hβ_diff_s : DifferentiableAt ℝ (fun s ↦ βfn r s) t := by
    have hnum := ((hh_ds.const_mul (m : ℝ)).mul hu_ds)
    have hden := (hu_ds.sub hh_ds).const_mul r
    exact ((hur_ds.sub (hhr_ds.const_mul (2 / (γ - 1)))).sub
      (hnum.div hden hden_x)).differentiableAt
  have hβr_has : HasDerivAt (fun x ↦ βfn x t) (partialR βfn r t) r := hβ_diff_x.hasDerivAt
  have hβt_has : HasDerivAt (fun s ↦ βfn r s) (partialT βfn r t) t := hβ_diff_s.hasDerivAt
  have hprod_x :=
    hasDerivAt_weighted_prod (f := fun x ↦ h x t) hh_pos hh_dx hβr_has (weightExponent γ)
  have hprod_s :=
    hasDerivAt_weighted_prod (f := fun s ↦ h r s) hh_pos hh_ds hβt_has (weightExponent γ)
  have hbt_r : partialR βtildeFn r t =
      weightExponent γ * h r t ^ (weightExponent γ - 1) * partialR h r t * βfn r t +
        h r t ^ weightExponent γ * partialR βfn r t := by
    rw [partialR_def]
    exact hprod_x.deriv
  have hbt_t : partialT βtildeFn r t =
      weightExponent γ * h r t ^ (weightExponent γ - 1) * partialT h r t * βfn r t +
        h r t ^ weightExponent γ * partialT βfn r t := by
    rw [partialT_def]
    exact hprod_s.deriv
  have hd1_h := charDeriv1_h_eq hγ hr_pos.ne' hc2 hmass0
  have hd1_β := charDeriv1_gradBeta_simplified hU hsol hγ hp hc1 hc2
  have hpow_neg : h r t ^ (-weightExponent γ) * (h r t ^ weightExponent γ) ^ 2 =
      h r t ^ weightExponent γ := by
    rw [sq, ← mul_assoc, ← Real.rpow_add hh_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hpow_sub1 : h r t ^ (weightExponent γ - 1) * h r t = h r t ^ weightExponent γ := by
    conv_lhs => arg 2; rw [← Real.rpow_one (h r t)]
    rw [← Real.rpow_add hh_pos, sub_add_cancel]
  have hcomb :
      charDeriv1 (u r t) (h r t) (partialT βtildeFn r t) (partialR βtildeFn r t) =
        weightExponent γ * h r t ^ (weightExponent γ - 1) *
          charDeriv1 (u r t) (h r t) (partialT h r t) (partialR h r t) * βfn r t +
        h r t ^ weightExponent γ *
          charDeriv1 (u r t) (h r t) (partialT βfn r t) (partialR βfn r t) := by
    rw [charDeriv1_def, charDeriv1_def, charDeriv1_def, hbt_t, hbt_r]
    ring
  rw [hcomb, hd1_h, hd1_β]
  dsimp only [αtilde, βtilde, βfn, hr, ur]
  rw [weightedAlpha_def, weightedBeta_def, weightExponent_def, riccatiCoeffA1_def,
    charSpeed1_def, charSpeed2_def] at *
  set α := gradAlpha m γ r (h r t) (u r t) (partialR h r t) (partialR u r t)
  set β := gradBeta m γ r (h r t) (u r t) (partialR h r t) (partialR u r t)
  set lam := (γ - 3) / (2 * (γ - 1))
  have hpow_neg' : h r t ^ (-lam) * (h r t ^ lam * β) ^ 2 = h r t ^ lam * β ^ 2 := by
    calc
      h r t ^ (-lam) * (h r t ^ lam * β) ^ 2 =
          (h r t ^ (-lam) * h r t ^ lam) * h r t ^ lam * β ^ 2 := by ring
      _ = h r t ^ (-lam + lam) * h r t ^ lam * β ^ 2 := by rw [← Real.rpow_add hh_pos]
      _ = h r t ^ lam * β ^ 2 := by simp
  have hpow_neg1' :
      ∀ c : ℝ, c * h r t ^ (-lam) * (h r t ^ lam * β) ^ 2 = c * (h r t ^ lam * β ^ 2) :=
    fun c ↦ by rw [mul_assoc, hpow_neg']
  have hpow_sub1' :
      lam * h r t ^ (lam - 1) *
        (-((γ - 1) / 2) * h r t *
          (α + (m : ℝ) * u r t ^ 2 / (r * (u r t + h r t)))) * β =
      lam * (-((γ - 1) / 2)) * (h r t ^ lam) *
        (α + (m : ℝ) * u r t ^ 2 / (r * (u r t + h r t))) * β := by
    have hp1 : h r t ^ (lam - 1) * h r t = h r t ^ lam := by
      conv_lhs => arg 2; rw [← Real.rpow_one (h r t)]
      rw [← Real.rpow_add hh_pos, sub_add_cancel]
    calc
      lam * h r t ^ (lam - 1) *
          (-((γ - 1) / 2) * h r t *
            (α + (m : ℝ) * u r t ^ 2 / (r * (u r t + h r t)))) * β
        = lam * (-((γ - 1) / 2)) * (h r t ^ (lam - 1) * h r t) *
            (α + (m : ℝ) * u r t ^ 2 / (r * (u r t + h r t))) * β := by ring
      _ = lam * (-((γ - 1) / 2)) * (h r t ^ lam) *
            (α + (m : ℝ) * u r t ^ 2 / (r * (u r t + h r t))) * β := by rw [hp1]
  rw [hpow_neg1' (-((γ + 1) / 4)), hpow_sub1']
  dsimp only [lam]
  field_simp [hγ1, hr_pos.ne', hc1, hc2]
  ring

/-- **Weighted Riccati equation for $\tilde{\alpha}$ (`\eqref{a4}` second equation)**:
$\partial_2 \tilde{\alpha} = -\frac{\gamma+1}{4} h^{-\frac{\gamma-3}{2(\gamma-1)}}\tilde{\alpha}^2 +
\frac{m c_1}{2 r c_2^2}\bigl(\frac{\gamma-1}{2}u^2 - h^2\bigr)\tilde{\beta} -
\frac{m[(\gamma-3)u^2 + (u-h)^2]}{2 r c_2}\tilde{\alpha}$. -/
theorem charDeriv2_weightedAlpha_eq {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hγ : γ ≠ 1) (hp : (r, t) ∈ U)
    (hc1 : charSpeed1 (u r t) (h r t) ≠ 0) (hc2 : charSpeed2 (u r t) (h r t) ≠ 0) :
    let hr := partialR h r t
    let ur := partialR u r t
    let αtildeFn := fun x s ↦
      weightedAlpha γ (h x s) (gradAlpha m γ x (h x s) (u x s) (partialR h x s) (partialR u x s))
    let αtilde := weightedAlpha γ (h r t) (gradAlpha m γ r (h r t) (u r t) hr ur)
    let βtilde := weightedBeta γ (h r t) (gradBeta m γ r (h r t) (u r t) hr ur)
    charDeriv2 (u r t) (h r t) (partialT αtildeFn r t) (partialR αtildeFn r t) =
      -((γ + 1) / 4) * h r t ^ (-weightExponent γ) * αtilde ^ 2 +
        ((m : ℝ) * charSpeed1 (u r t) (h r t) / (2 * r * charSpeed2 (u r t) (h r t) ^ 2)) *
          (((γ - 1) / 2) * u r t ^ 2 - h r t ^ 2) * βtilde -
        ((m : ℝ) * ((γ - 3) * u r t ^ 2 + (u r t - h r t) ^ 2) /
          (2 * r * charSpeed2 (u r t) (h r t))) * αtilde := by
  intro hr ur αtildeFn αtilde βtilde
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  obtain ⟨hr_pos, hh_pos, hmass0, hh_dx, hh_ds, hhr_dx, hhr_ds, hu_dx, hu_ds, hur_dx, hur_ds⟩ :=
    c2_euler_partials_at hU hsol hp
  set αfn := fun x s ↦ gradAlpha m γ x (h x s) (u x s) (partialR h x s) (partialR u x s)
  have hc2' : u r t + h r t ≠ 0 := by simpa only [charSpeed2_def] using hc2
  have hden_x : r * (u r t + h r t) ≠ 0 := mul_ne_zero hr_pos.ne' hc2'
  have hα_diff_x : DifferentiableAt ℝ (fun x ↦ αfn x t) r := by
    have hnum := ((hh_dx.const_mul (m : ℝ)).mul hu_dx)
    have hden := (hasDerivAt_id' r).mul (hu_dx.add hh_dx)
    exact ((hur_dx.add (hhr_dx.const_mul (2 / (γ - 1)))).add
      (hnum.div hden hden_x)).differentiableAt
  have hα_diff_s : DifferentiableAt ℝ (fun s ↦ αfn r s) t := by
    have hnum := ((hh_ds.const_mul (m : ℝ)).mul hu_ds)
    have hden := (hu_ds.add hh_ds).const_mul r
    exact ((hur_ds.add (hhr_ds.const_mul (2 / (γ - 1)))).add
      (hnum.div hden hden_x)).differentiableAt
  have hαr_has : HasDerivAt (fun x ↦ αfn x t) (partialR αfn r t) r := hα_diff_x.hasDerivAt
  have hαt_has : HasDerivAt (fun s ↦ αfn r s) (partialT αfn r t) t := hα_diff_s.hasDerivAt
  have hprod_x :=
    hasDerivAt_weighted_prod (f := fun x ↦ h x t) hh_pos hh_dx hαr_has (weightExponent γ)
  have hprod_s :=
    hasDerivAt_weighted_prod (f := fun s ↦ h r s) hh_pos hh_ds hαt_has (weightExponent γ)
  have hat_r : partialR αtildeFn r t =
      weightExponent γ * h r t ^ (weightExponent γ - 1) * partialR h r t * αfn r t +
        h r t ^ weightExponent γ * partialR αfn r t := by
    rw [partialR_def]
    exact hprod_x.deriv
  have hat_t : partialT αtildeFn r t =
      weightExponent γ * h r t ^ (weightExponent γ - 1) * partialT h r t * αfn r t +
        h r t ^ weightExponent γ * partialT αfn r t := by
    rw [partialT_def]
    exact hprod_s.deriv
  have hd2_h := charDeriv2_h_eq hγ hr_pos.ne' hc1 hmass0
  have hd2_α := charDeriv2_gradAlpha_simplified hU hsol hγ hp hc1 hc2
  have hcomb :
      charDeriv2 (u r t) (h r t) (partialT αtildeFn r t) (partialR αtildeFn r t) =
        weightExponent γ * h r t ^ (weightExponent γ - 1) *
          charDeriv2 (u r t) (h r t) (partialT h r t) (partialR h r t) * αfn r t +
        h r t ^ weightExponent γ *
          charDeriv2 (u r t) (h r t) (partialT αfn r t) (partialR αfn r t) := by
    rw [charDeriv2_def, charDeriv2_def, charDeriv2_def, hat_t, hat_r]
    ring
  rw [hcomb, hd2_h, hd2_α]
  dsimp only [αtilde, βtilde, αfn, hr, ur]
  rw [weightedAlpha_def, weightedBeta_def, weightExponent_def, riccatiCoeffA2_def,
    charSpeed1_def, charSpeed2_def] at *
  set α := gradAlpha m γ r (h r t) (u r t) (partialR h r t) (partialR u r t)
  set β := gradBeta m γ r (h r t) (u r t) (partialR h r t) (partialR u r t)
  set lam := (γ - 3) / (2 * (γ - 1))
  have hpow_neg' : h r t ^ (-lam) * (h r t ^ lam * α) ^ 2 = h r t ^ lam * α ^ 2 := by
    calc
      h r t ^ (-lam) * (h r t ^ lam * α) ^ 2 =
          (h r t ^ (-lam) * h r t ^ lam) * h r t ^ lam * α ^ 2 := by ring
      _ = h r t ^ (-lam + lam) * h r t ^ lam * α ^ 2 := by rw [← Real.rpow_add hh_pos]
      _ = h r t ^ lam * α ^ 2 := by simp
  have hpow_neg1' :
      ∀ c : ℝ, c * h r t ^ (-lam) * (h r t ^ lam * α) ^ 2 = c * (h r t ^ lam * α ^ 2) :=
    fun c ↦ by rw [mul_assoc, hpow_neg']
  have hpow_sub1' :
      lam * h r t ^ (lam - 1) *
        (-((γ - 1) / 2) * h r t *
          (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t)))) * α =
      lam * (-((γ - 1) / 2)) * (h r t ^ lam) *
        (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t))) * α := by
    have hp1 : h r t ^ (lam - 1) * h r t = h r t ^ lam := by
      conv_lhs => arg 2; rw [← Real.rpow_one (h r t)]
      rw [← Real.rpow_add hh_pos, sub_add_cancel]
    calc
      lam * h r t ^ (lam - 1) *
          (-((γ - 1) / 2) * h r t *
            (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t)))) * α
        = lam * (-((γ - 1) / 2)) * (h r t ^ (lam - 1) * h r t) *
            (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t))) * α := by ring
      _ = lam * (-((γ - 1) / 2)) * (h r t ^ lam) *
            (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t))) * α := by rw [hp1]
  rw [hpow_neg1' (-((γ + 1) / 4)), hpow_sub1']
  dsimp only [lam]
  field_simp [hγ1, hr_pos.ne', hc1, hc2]
  ring

/-- **Dual-weighted `2`-characteristic transport identity (`\eqref{3.22}`)**:
$\partial_2\bigl(h^{-\frac{\gamma+1}{2(\gamma-1)}} \tilde{\alpha}\bigr) =
\bigl\{\frac{\gamma+1}{4} h^{-\frac{\gamma-3}{2(\gamma-1)}}\tilde{\alpha} +
\frac{m c_1}{2 r c_2^2}(\frac{\gamma-1}{2}u^2 - h^2)\bigr\}
h^{-\frac{\gamma+1}{2(\gamma-1)}}(\tilde{\beta} - \tilde{\alpha}) +
\frac{m u^2 [c_2^2 + (\gamma-3)h^2]}{r c_1 c_2^2}
h^{-\frac{\gamma+1}{2(\gamma-1)}}\tilde{\alpha}$. -/
theorem charDeriv2_dualWeightedAlpha_eq {m : ℕ} {γ r t : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hγ : γ ≠ 1) (hp : (r, t) ∈ U)
    (hc1 : charSpeed1 (u r t) (h r t) ≠ 0) (hc2 : charSpeed2 (u r t) (h r t) ≠ 0) :
    let hr := partialR h r t
    let ur := partialR u r t
    let αtildeFn := fun x s ↦
      weightedAlpha γ (h x s) (gradAlpha m γ x (h x s) (u x s) (partialR h x s) (partialR u x s))
    let qFn := fun x s ↦ h x s ^ (-dualWeightExponent γ) * αtildeFn x s
    let αtilde := weightedAlpha γ (h r t) (gradAlpha m γ r (h r t) (u r t) hr ur)
    let βtilde := weightedBeta γ (h r t) (gradBeta m γ r (h r t) (u r t) hr ur)
    charDeriv2 (u r t) (h r t) (partialT qFn r t) (partialR qFn r t) =
      (((γ + 1) / 4) * h r t ^ (-weightExponent γ) * αtilde +
        ((m : ℝ) * charSpeed1 (u r t) (h r t) / (2 * r * charSpeed2 (u r t) (h r t) ^ 2)) *
          (((γ - 1) / 2) * u r t ^ 2 - h r t ^ 2)) *
        (h r t ^ (-dualWeightExponent γ) * (βtilde - αtilde)) +
      (((m : ℝ) * u r t ^ 2 * (charSpeed2 (u r t) (h r t) ^ 2 + (γ - 3) * h r t ^ 2)) /
        (r * charSpeed1 (u r t) (h r t) * charSpeed2 (u r t) (h r t) ^ 2)) *
        (h r t ^ (-dualWeightExponent γ) * αtilde) := by
  intro hr ur αtildeFn qFn αtilde βtilde
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  obtain ⟨hr_pos, hh_pos, hmass0, hh_dx, hh_ds, hhr_dx, hhr_ds, hu_dx, hu_ds, hur_dx, hur_ds⟩ :=
    c2_euler_partials_at hU hsol hp
  set αfn := fun x s ↦ gradAlpha m γ x (h x s) (u x s) (partialR h x s) (partialR u x s)
  have hc2' : u r t + h r t ≠ 0 := by simpa only [charSpeed2_def] using hc2
  have hden_x : r * (u r t + h r t) ≠ 0 := mul_ne_zero hr_pos.ne' hc2'
  have hα_diff_x : DifferentiableAt ℝ (fun x ↦ αfn x t) r := by
    have hnum := ((hh_dx.const_mul (m : ℝ)).mul hu_dx)
    have hden := (hasDerivAt_id' r).mul (hu_dx.add hh_dx)
    exact ((hur_dx.add (hhr_dx.const_mul (2 / (γ - 1)))).add
      (hnum.div hden hden_x)).differentiableAt
  have hα_diff_s : DifferentiableAt ℝ (fun s ↦ αfn r s) t := by
    have hnum := ((hh_ds.const_mul (m : ℝ)).mul hu_ds)
    have hden := (hu_ds.add hh_ds).const_mul r
    exact ((hur_ds.add (hhr_ds.const_mul (2 / (γ - 1)))).add
      (hnum.div hden hden_x)).differentiableAt
  have hαt_diff_x : DifferentiableAt ℝ (fun x ↦ αtildeFn x t) r :=
    (hasDerivAt_weighted_prod (f := fun x ↦ h x t)
      hh_pos hh_dx hα_diff_x.hasDerivAt (weightExponent γ)).differentiableAt
  have hαt_diff_s : DifferentiableAt ℝ (fun s ↦ αtildeFn r s) t :=
    (hasDerivAt_weighted_prod (f := fun s ↦ h r s)
      hh_pos hh_ds hα_diff_s.hasDerivAt (weightExponent γ)).differentiableAt
  have hprod_x := hasDerivAt_weighted_prod (f := fun x ↦ h x t)
    hh_pos hh_dx hαt_diff_x.hasDerivAt (-dualWeightExponent γ)
  have hprod_s := hasDerivAt_weighted_prod (f := fun s ↦ h r s)
    hh_pos hh_ds hαt_diff_s.hasDerivAt (-dualWeightExponent γ)
  have hqr_eq : partialR qFn r t =
      (-dualWeightExponent γ) * h r t ^ (-dualWeightExponent γ - 1) *
          partialR h r t * αtildeFn r t +
        h r t ^ (-dualWeightExponent γ) * partialR αtildeFn r t := by
    rw [partialR_def]
    exact hprod_x.deriv
  have hqt_eq : partialT qFn r t =
      (-dualWeightExponent γ) * h r t ^ (-dualWeightExponent γ - 1) *
          partialT h r t * αtildeFn r t +
        h r t ^ (-dualWeightExponent γ) * partialT αtildeFn r t := by
    rw [partialT_def]
    exact hprod_s.deriv
  have hcomb :
      charDeriv2 (u r t) (h r t) (partialT qFn r t) (partialR qFn r t) =
        (-dualWeightExponent γ) * h r t ^ (-dualWeightExponent γ - 1) *
          charDeriv2 (u r t) (h r t) (partialT h r t) (partialR h r t) * αtildeFn r t +
        h r t ^ (-dualWeightExponent γ) *
          charDeriv2 (u r t) (h r t) (partialT αtildeFn r t) (partialR αtildeFn r t) := by
    rw [charDeriv2_def, charDeriv2_def, charDeriv2_def, hqt_eq, hqr_eq]
    ring
  have hd2_h := charDeriv2_h_eq hγ hr_pos.ne' hc1 hmass0
  have hd2_αt := charDeriv2_weightedAlpha_eq hU hsol hγ hp hc1 hc2
  rw [hcomb, hd2_h, hd2_αt]
  dsimp only [αtildeFn, αtilde, βtilde, hr, ur]
  rw [weightedAlpha_def, weightedBeta_def, weightExponent_def, dualWeightExponent_def,
    charSpeed1_def, charSpeed2_def] at *
  set α := gradAlpha m γ r (h r t) (u r t) (partialR h r t) (partialR u r t)
  set β := gradBeta m γ r (h r t) (u r t) (partialR h r t) (partialR u r t)
  set lam := (γ - 3) / (2 * (γ - 1))
  set mu := (γ + 1) / (2 * (γ - 1))
  have hp_sub1 : h r t ^ (-mu - 1) * h r t = h r t ^ (-mu) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (h r t)]
    rw [← Real.rpow_add hh_pos, sub_add_cancel]
  have hp_sq : h r t ^ (-lam) * (h r t ^ lam * α) ^ 2 = h r t ^ lam * α ^ 2 := by
    calc
      h r t ^ (-lam) * (h r t ^ lam * α) ^ 2 =
          (h r t ^ (-lam) * h r t ^ lam) * h r t ^ lam * α ^ 2 := by ring
      _ = h r t ^ (-lam + lam) * h r t ^ lam * α ^ 2 := by rw [← Real.rpow_add hh_pos]
      _ = h r t ^ lam * α ^ 2 := by simp
  have hp_sq1 : ∀ c : ℝ, c * h r t ^ (-lam) * (h r t ^ lam * α) ^ 2 = c * (h r t ^ lam * α ^ 2) :=
    fun c ↦ by rw [mul_assoc, hp_sq]
  have hp_left :
      (-mu) * h r t ^ (-mu - 1) *
        (-((γ - 1) / 2) * h r t *
          (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t)))) *
        (h r t ^ lam * α) =
      h r t ^ (-mu) * h r t ^ lam *
        ((-mu) * (-((γ - 1) / 2)) *
          (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t))) * α) := by
    calc
      (-mu) * h r t ^ (-mu - 1) *
          (-((γ - 1) / 2) * h r t *
            (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t)))) *
          (h r t ^ lam * α)
        = (h r t ^ (-mu - 1) * h r t) * h r t ^ lam *
            ((-mu) * (-((γ - 1) / 2)) *
              (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t))) * α) := by ring
      _ = h r t ^ (-mu) * h r t ^ lam *
            ((-mu) * (-((γ - 1) / 2)) *
              (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t))) * α) := by rw [hp_sub1]
  have hp_rhs : h r t ^ (-lam) * (h r t ^ lam * α) = α := by
    rw [← mul_assoc, ← Real.rpow_add hh_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hp_rhs1 : ∀ c : ℝ, c * h r t ^ (-lam) * (h r t ^ lam * α) = c * α :=
    fun c ↦ by rw [mul_assoc, hp_rhs]
  rw [hp_left, hp_sq1 (-((γ + 1) / 4)), hp_rhs1 ((γ + 1) / 4)]
  dsimp only [mu]
  have hfactor : ∀ X Y : ℝ,
      h r t ^ (-((γ + 1) / (2 * (γ - 1)))) * (h r t ^ lam * X) =
        h r t ^ (-((γ + 1) / (2 * (γ - 1)))) * (h r t ^ lam * Y) ↔
      X = Y := by
    intro X Y
    constructor
    · intro hEq
      have hpos1 : 0 < h r t ^ (-((γ + 1) / (2 * (γ - 1)))) := Real.rpow_pos_of_pos hh_pos _
      have hpos2 : 0 < h r t ^ lam := Real.rpow_pos_of_pos hh_pos _
      exact mul_left_cancel₀ hpos2.ne' (mul_left_cancel₀ hpos1.ne' hEq)
    · intro hEq
      rw [hEq]
  calc
    h r t ^ (-((γ + 1) / (2 * (γ - 1)))) * h r t ^ lam *
        (-((γ + 1) / (2 * (γ - 1))) * (-((γ - 1) / 2)) *
          (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t))) * α) +
      h r t ^ (-((γ + 1) / (2 * (γ - 1)))) *
        (-((γ + 1) / 4) * (h r t ^ lam * α ^ 2) +
          (m : ℝ) * (u r t - h r t) / (2 * r * (u r t + h r t) ^ 2) *
            ((γ - 1) / 2 * u r t ^ 2 - h r t ^ 2) * (h r t ^ lam * β) -
          (m : ℝ) * ((γ - 3) * u r t ^ 2 + (u r t - h r t) ^ 2) /
            (2 * r * (u r t + h r t)) * (h r t ^ lam * α))
      = h r t ^ (-((γ + 1) / (2 * (γ - 1)))) *
          (h r t ^ lam *
            (-((γ + 1) / (2 * (γ - 1))) * (-((γ - 1) / 2)) *
              (β + (m : ℝ) * u r t ^ 2 / (r * (u r t - h r t))) * α -
              ((γ + 1) / 4) * α ^ 2 +
              (m : ℝ) * (u r t - h r t) / (2 * r * (u r t + h r t) ^ 2) *
                ((γ - 1) / 2 * u r t ^ 2 - h r t ^ 2) * β -
              (m : ℝ) * ((γ - 3) * u r t ^ 2 + (u r t - h r t) ^ 2) /
                (2 * r * (u r t + h r t)) * α)) := by ring
    _ = h r t ^ (-((γ + 1) / (2 * (γ - 1)))) *
          (h r t ^ lam *
            ((((γ + 1) / 4) * α +
              (m : ℝ) * (u r t - h r t) / (2 * r * (u r t + h r t) ^ 2) *
                ((γ - 1) / 2 * u r t ^ 2 - h r t ^ 2)) * (β - α) +
              (m : ℝ) * u r t ^ 2 * ((u r t + h r t) ^ 2 + (γ - 3) * h r t ^ 2) /
                (r * (u r t - h r t) * (u r t + h r t) ^ 2) * α)) := by
        rw [hfactor]
        field_simp [hγ1, hr_pos.ne', hc1, hc2]
        ring
    _ = (((γ + 1) / 4) * α +
          (m : ℝ) * (u r t - h r t) / (2 * r * (u r t + h r t) ^ 2) *
            ((γ - 1) / 2 * u r t ^ 2 - h r t ^ 2)) *
          (h r t ^ (-((γ + 1) / (2 * (γ - 1)))) * (h r t ^ lam * β - h r t ^ lam * α)) +
        (m : ℝ) * u r t ^ 2 * ((u r t + h r t) ^ 2 + (γ - 3) * h r t ^ 2) /
          (r * (u r t - h r t) * (u r t + h r t) ^ 2) *
          (h r t ^ (-((γ + 1) / (2 * (γ - 1)))) * (h r t ^ lam * α)) := by ring

end

end

end Papers.arxiv_2511_15180
