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

public import Papers.arxiv_2504_18303.FlattenedMHD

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
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Front Evolution Equations and Convective Operators

This module formalizes the second-order boundary evolution equations for the discontinuity front on
the flat interface $\Gamma$, a smooth strictly positive-density compressible MHD counterexample
witnessing the mixed-derivative coefficient discrepancy in the printed averaged front-evolution
equation `(1.27)`, and the space-time convective operators from Subsections 1.2 and 1.3 of Binqiang
Xie, Yueyang Feng, and Ying Zhang, *"The stability of current vortex sheets with transverse
magnetic field"*, `arXiv:2504.18303v1`, under standard Lean axioms.

## Main declarations

- **Front evolution equations on $\Gamma$**:
  `tangentialPartial2`, `tangentialTimePartial`, `flattened_front_evolution_upper`,
  `flattened_front_evolution_lower`, `flattened_front_evolution_avg`,
  `exists_smooth_mhd_counterexample_printed_front_evolution`.
- **Convective derivative operators**:
  `convectiveOp`, `flattenedConvectiveOp`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Equations `(1.25)`–`(1.27)`: `tangentialPartial2`, `tangentialTimePartial`,
  `flattened_front_evolution_upper`, `flattened_front_evolution_lower`,
  `flattened_front_evolution_avg`, and
  `exists_smooth_mhd_counterexample_printed_front_evolution`.
- Subsection 1.3 (`(1.28)`): `convectiveOp`, `flattenedConvectiveOp`.

## Formalization Notes

- In Subsection 1.2 (`(1.27)`), averaging `(1.25)` and `(1.26)` yields the mixed tangential
  second-derivative term $(v_1^+ v_2^+ + v_1^- v_2^-) \partial_{12}^2 f$, whereas `(1.27)` prints
  $(v_1^+ v_2^+ + v_1^- v_2^-) v_1^- v_2^- \partial_{12}^2 f$ with an extraneous factor
  $v_1^- v_2^-$; `exists_smooth_mhd_counterexample_printed_front_evolution` constructs a smooth
  strictly positive-density compressible MHD solution on which the printed formula leaves a nonzero
  residual.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2504_18303

open Filter Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma vec3_eq_sum' (x : E3) :
    x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
      x 2 • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp

private lemma inner_eq_coord_sum' (u v : E3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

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

private lemma sndFDeriv_directional_comm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} (hF : ContDiff ℝ 2 F) (p v w : E) :
    deriv (fun s : ℝ ↦ fderiv ℝ F (p + s • v) w) 0 =
      deriv (fun s : ℝ ↦ fderiv ℝ F (p + s • w) v) 0 := by
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have hd : ∀ a b : E, HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (p + s • a) b)
      (fderiv ℝ (fderiv ℝ F) p a b) 0 := fun a b ↦ by
    have hev : HasFDerivAt (fun q : E ↦ fderiv ℝ F q b)
        ((ContinuousLinearMap.apply ℝ G b).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      (ContinuousLinearMap.apply ℝ G b).hasFDerivAt.comp p hF'.hasFDerivAt
    simpa [hev.fderiv] using hasDerivAt_line (v := a) hev.differentiableAt
  rw [(hd v w).deriv, (hd w v).deriv, (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w]

private lemma eq_of_mem_closure_of_continuousAt {E G : Type*} [TopologicalSpace E]
    [TopologicalSpace G] [T2Space G] {U : Set E} {x : E} {L R : E → G}
    (hx : x ∈ closure U) (hL : ContinuousAt L x) (hR : ContinuousAt R x)
    (hU : ∀ y ∈ U, L y = R y) : L x = R x := by
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y hy ↦ (hU y hy).symm)))

private lemma norm_single2_eq_one : ‖(EuclideanSpace.single 2 (1 : ℝ) : E3)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_eq_coord_sum']
  simp

private lemma flatInterface_subset_closure_upperHalfSpace :
    flatInterface ⊆ closure upperHalfSpace := fun x hx ↦ by
  rw [Metric.mem_closure_iff]; intro ε hε
  refine ⟨x + (ε / 2) • EuclideanSpace.single 2 (1 : ℝ),
    by simp [mem_upperHalfSpace, mem_flatInterface.mp hx, hε], ?_⟩
  have hsub : x - (x + (ε / 2) • EuclideanSpace.single 2 (1 : ℝ)) =
      (-(ε / 2)) • EuclideanSpace.single 2 (1 : ℝ) := by ext i; simp
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε),
    norm_single2_eq_one, mul_one]; linarith

private lemma flatInterface_subset_closure_lowerHalfSpace :
    flatInterface ⊆ closure lowerHalfSpace := fun x hx ↦ by
  rw [Metric.mem_closure_iff]; intro ε hε
  refine ⟨x - (ε / 2) • EuclideanSpace.single 2 (1 : ℝ),
    by simp [mem_lowerHalfSpace, mem_flatInterface.mp hx, hε], ?_⟩
  have hsub : x - (x - (ε / 2) • EuclideanSpace.single 2 (1 : ℝ)) =
      (ε / 2) • EuclideanSpace.single 2 (1 : ℝ) := by ext i; simp
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε),
    norm_single2_eq_one, mul_one]; linarith

private lemma continuousAt_vec3 {E : Type*} [TopologicalSpace E] {g : E → E3} {x : E}
    (h0 : ContinuousAt (fun y ↦ g y 0) x) (h1 : ContinuousAt (fun y ↦ g y 1) x)
    (h2 : ContinuousAt (fun y ↦ g y 2) x) : ContinuousAt g x := by
  rw [funext fun y ↦ vec3_eq_sum' (g y)]
  exact ((h0.smul continuousAt_const).add (h1.smul continuousAt_const)).add
    (h2.smul continuousAt_const)

/-! ### 1. Front Evolution Equations on the Flat Interface -/

/-- Second-order tangential partial derivative $\partial_{x_i}\partial_{x_j} g(x')$. -/
def tangentialPartial2 (i j : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  tangentialPartial i (tangentialPartial j g) x'

/-- Mixed tangential-time partial derivative $\partial_{x_i}\partial_t f(t, x')$. -/
def tangentialTimePartial (i : Fin 2) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  tangentialPartial i (fun y' ↦ deriv (fun s ↦ f s y') t) x'

lemma tangentialPartial2_def (i j : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    tangentialPartial2 i j g x' = tangentialPartial i (tangentialPartial j g) x' := rfl
@[simp, grind =] lemma tangentialPartial2_apply (i j : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    tangentialPartial2 i j g x' = tangentialPartial i (tangentialPartial j g) x' := rfl
lemma tangentialTimePartial_def (i : Fin 2) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    tangentialTimePartial i f t x' = tangentialPartial i (fun y' ↦ deriv (fun s ↦ f s y') t) x' :=
  rfl
@[simp, grind =] lemma tangentialTimePartial_apply (i : Fin 2)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    tangentialTimePartial i f t x' = tangentialPartial i (fun y' ↦ deriv (fun s ↦ f s y') t) x' :=
  rfl

private lemma tangentialPartial2_symm {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) (i j : Fin 2) (x' : E2) :
    tangentialPartial2 i j g x' = tangentialPartial2 j i g x' := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have heq : ∀ a b : Fin 2, tangentialPartial2 a b g x' =
      deriv (fun s : ℝ ↦ fderiv ℝ g (x' + s • EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1)) 0 := fun a b ↦ by
    rw [tangentialPartial2_def, tangentialPartial_def]
    congr 1; ext s; exact tangentialPartial_eq_fderiv (hgd _)
  rw [heq i j, heq j i]
  exact sndFDeriv_directional_comm hg x' (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma deriv_tangentialPartial_comm {f : ℝ → E2 → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (i : Fin 2) (t : ℝ) (x' : E2) :
    deriv (fun s ↦ tangentialPartial i (f s) x') t = tangentialTimePartial i f t x' := by
  let F := Function.uncurry f; have hFd : Differentiable ℝ F := hf.differentiable (by simp)
  have hL : deriv (fun s ↦ tangentialPartial i (f s) x') t =
      deriv (fun s : ℝ ↦ fderiv ℝ F ((t, x') + s • ((1 : ℝ), (0 : E2)))
        (0, EuclideanSpace.single i 1)) 0 := by
    have hshift : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have h1 : ∀ r : ℝ, tangentialPartial i (f r) x' =
        fderiv ℝ F (r, x') (0, EuclideanSpace.single i 1) := fun r ↦ by
      have hsp := hasFDerivAt_space_of_uncurry (hFd (r, x'))
      rw [tangentialPartial_eq_fderiv hsp.differentiableAt, hsp.fderiv]; rfl
    have hdiff :
        DifferentiableAt ℝ (fun r ↦ fderiv ℝ F (r, x') (0, EuclideanSpace.single i 1)) t := by
      have hF' := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t, x')
      have hp : HasDerivAt (fun r : ℝ ↦ (r, x')) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x')
      have hev := (ContinuousLinearMap.apply ℝ ℝ
        ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp (t, x') hF'.hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt t hev hp).differentiableAt
    have hd0 : HasDerivAt (fun r ↦ fderiv ℝ F (r, x') (0, EuclideanSpace.single i 1))
        (deriv (fun r ↦ fderiv ℝ F (r, x') (0, EuclideanSpace.single i 1)) t) (t + 0) := by
      simpa using hdiff.hasDerivAt
    have hc := HasDerivAt.comp 0 hd0 hshift; simp_rw [h1]
    have hfun : ((fun r ↦ fderiv ℝ F (r, x') (0, EuclideanSpace.single i 1)) ∘ fun s ↦ t + s) =
        fun s : ℝ ↦ fderiv ℝ F ((t, x') + s • ((1 : ℝ), (0 : E2)))
          (0, EuclideanSpace.single i 1) := by ext s; simp
    rw [← hfun, hc.deriv, mul_one]
  have hR : tangentialTimePartial i f t x' =
      deriv (fun s : ℝ ↦ fderiv ℝ F ((t, x') + s • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
        (1, 0)) 0 := by
    rw [tangentialTimePartial_def, tangentialPartial_def]; congr 1; ext s
    simpa using (hasDerivAt_time_of_uncurry (hFd _)).deriv
  rw [hL, hR]; exact sndFDeriv_directional_comm hf (t, x') (1, 0) (0, EuclideanSpace.single i 1)

private lemma momentum_eq_on_flatInterface {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    {U : Set E3} {f : ℝ → E2 → ℝ} {h : ℝ → E3 → ℝ} {v B : ℝ → E3 → E3}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hcl : flatInterface ⊆ closure U)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hh : ContDiff ℝ 1 (Function.uncurry h))
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hSol : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I U h v B)
    {t : ℝ} (ht : t ∈ I) {x : E3} (hx : x ∈ flatInterface) :
    let ψ := frontExtension χ a f
    deriv (fun s ↦ v s x) t + directionalDeriv (modifiedVel ψ t (v t) x) (v t) x +
      logSoundSpeedSq γGas (h t x) • flattenedGrad ψ t (h t) x +
      (Real.exp (h t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x =
        (Real.exp (h t x))⁻¹ • directionalDeriv (modifiedMag ψ t (B t) x) (B t) x := by
  let ψ := frontExtension χ a f
  have hψ : ContDiff ℝ 1 (Function.uncurry ψ) := contDiff_uncurry_frontExtension hχ hf
  have hdt_cont : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : ℝ → E3 → G},
      ContDiff ℝ 1 (Function.uncurry Φ) → Continuous (fun y ↦ deriv (fun s ↦ Φ s y) t) :=
    fun {G _ _ Φ} hΦ ↦ by
      rw [show (fun y ↦ deriv (fun s ↦ Φ s y) t) =
          fun y ↦ fderiv ℝ (Function.uncurry Φ) (t, y) (1, 0) from
        funext fun y ↦ (hasDerivAt_time_of_uncurry (hΦ.differentiable one_ne_zero (t, y))).deriv]
      exact (ContinuousLinearMap.apply ℝ G _).continuous.comp
        ((hΦ.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  have hdir_at : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : E3 → E3}
      {Φ : ℝ → E3 → G}, ContinuousAt W x → ContDiff ℝ 1 (Function.uncurry Φ) →
      ContinuousAt (fun y ↦ directionalDeriv (W y) (Φ t) y) x := fun {G _ _ W Φ} hW hΦ ↦ by
    rw [show (fun y ↦ directionalDeriv (W y) (Φ t) y) =
        fun y ↦ fderiv ℝ (Function.uncurry Φ) (t, y) (0, W y) from funext fun y ↦ by
      rw [directionalDeriv_def,
        (hasFDerivAt_space_of_uncurry (hΦ.differentiable one_ne_zero (t, y))).fderiv]; rfl]
    exact (((hΦ.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).continuousAt).clm_apply
      (continuousAt_const.prodMk hW)
  have hpart_at : ∀ (k : Fin 3) {Φ : ℝ → E3 → ℝ},
      ContDiff ℝ 1 (Function.uncurry Φ) → ContinuousAt (fun y ↦ partialDeriv k (Φ t) y) x :=
    fun k {Φ} hΦ ↦ by
      rw [show (fun y ↦ partialDeriv k (Φ t) y) =
          fun y ↦ directionalDeriv (EuclideanSpace.single k 1) (Φ t) y from funext fun y ↦
        partialDeriv_eq_fderiv
          (hasFDerivAt_space_of_uncurry (hΦ.differentiable one_ne_zero (t, y))).differentiableAt]
      exact hdir_at continuousAt_const hΦ
  have hJ_at : ContinuousAt (fun y ↦ flatteningJacobian ψ t y) x :=
    continuousAt_const.add (hpart_at 2 hψ)
  have hJx : flatteningJacobian ψ t x ≠ 0 := by
    rw [flatteningJacobian_frontExtension_flatInterface hχ ha f t hx]; exact one_ne_zero
  have hmod_at : ∀ {W : E3 → E3}, Continuous W → ContinuousAt (modifiedMag ψ t W) x :=
    fun {W} hW ↦ by
      have hc : ∀ i : Fin 3, ContinuousAt (fun y ↦ W y i) x :=
        fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hW).continuousAt
      refine continuousAt_vec3 (by simpa using hc 0) (by simpa using hc 1) ?_
      simp only [modifiedMag_two_coord]
      exact ((((hpart_at 0 hψ).neg.mul (hc 0)).sub ((hpart_at 1 hψ).mul (hc 1))).add
        (hc 2)).div hJ_at hJx
  have hv_cont : Continuous (v t) := hv.continuous.comp (continuous_const.prodMk continuous_id)
  have hB_cont : Continuous (B t) := hB.continuous.comp (continuous_const.prodMk continuous_id)
  have hh_cont : Continuous (h t) := hh.continuous.comp (continuous_const.prodMk continuous_id)
  have hvBrev_at : ContinuousAt (modifiedVel ψ t (v t)) x :=
    (hmod_at hv_cont).sub (continuousAt_vec3 continuousAt_const continuousAt_const
      (by simp only [vec3_two]; exact (hdt_cont hψ).continuousAt.div hJ_at hJx))
  have hA_at : ∀ k i : Fin 3, ContinuousAt (fun y ↦ invJacobianMatrix ψ t y k i) x := fun k i ↦ by
    fin_cases k <;> fin_cases i <;> simp only [invJacobianMatrix_def, Matrix.of_apply]
    any_goals exact continuousAt_const
    · exact (hpart_at 0 hψ).neg.div hJ_at hJx
    · exact (hpart_at 1 hψ).neg.div hJ_at hJx
    · exact continuousAt_const.div hJ_at hJx
  have hgrad_at : ∀ {Φ : ℝ → E3 → ℝ},
      ContDiff ℝ 1 (Function.uncurry Φ) → ContinuousAt (flattenedGrad ψ t (Φ t)) x :=
    fun {Φ} hΦ ↦ by
      have hs : ∀ k : Fin 3, ContinuousAt (fun y ↦ spatialGrad (Φ t) y k) x := fun k ↦ by
        rw [show (fun y ↦ spatialGrad (Φ t) y k) = fun y ↦ partialDeriv k (Φ t) y from
          funext fun y ↦ (partialDeriv_eq_fderiv (hasFDerivAt_space_of_uncurry
            (hΦ.differentiable one_ne_zero (t, y))).differentiableAt).symm]
        exact hpart_at k hΦ
      have hc : ∀ i : Fin 3, ContinuousAt (fun y ↦ flattenedGrad ψ t (Φ t) y i) x := fun i ↦ by
        simp only [flattenedGrad_apply, Fin.sum_univ_three]
        exact (((hA_at 0 i).mul (hs 0)).add ((hA_at 1 i).mul (hs 1))).add ((hA_at 2 i).mul (hs 2))
      exact continuousAt_vec3 (hc 0) (hc 1) (hc 2)
  have hBsq_c1 : ContDiff ℝ 1 (Function.uncurry fun s y ↦ ‖B s y‖ ^ 2 / 2) := by
    rw [show (Function.uncurry fun s y ↦ ‖B s y‖ ^ 2 / 2) =
        fun p ↦ (2 : ℝ)⁻¹ * ⟪Function.uncurry B p, Function.uncurry B p⟫_ℝ from
      funext fun ⟨s, y⟩ ↦ by
        change ‖B s y‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ⟪B s y, B s y⟫_ℝ
        rw [real_inner_self_eq_norm_sq]; ring]
    exact contDiff_const.mul (hB.inner ℝ hB)
  have hc2_at : ContinuousAt (fun y ↦ logSoundSpeedSq γGas (h t y)) x := by
    simp_rw [logSoundSpeedSq_def]
    exact ((hh_cont.mul continuous_const).rexp.const_mul γGas).continuousAt
  have hexp_at : ContinuousAt (fun y ↦ (Real.exp (h t y))⁻¹) x :=
    (hh_cont.rexp.inv₀ fun _ ↦ Real.exp_ne_zero _).continuousAt
  have hL : ContinuousAt (fun y ↦ deriv (fun s ↦ v s y) t +
      directionalDeriv (modifiedVel ψ t (v t) y) (v t) y +
      logSoundSpeedSq γGas (h t y) • flattenedGrad ψ t (h t) y +
      (Real.exp (h t y))⁻¹ • flattenedGrad ψ t (fun z ↦ ‖B t z‖ ^ 2 / 2) y) x :=
    (((hdt_cont hv).continuousAt.add (hdir_at hvBrev_at hv)).add
      (hc2_at.smul (hgrad_at hh))).add (hexp_at.smul (hgrad_at hBsq_c1))
  have hR : ContinuousAt (fun y ↦
      (Real.exp (h t y))⁻¹ • directionalDeriv (modifiedMag ψ t (B t) y) (B t) y) x :=
    hexp_at.smul (hdir_at (hmod_at hB_cont) hB)
  exact eq_of_mem_closure_of_continuousAt (hcl hx) hL hR fun y hy ↦ (hSol t ht y hy).2.1

private lemma directionalDeriv_of_two_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : E3} {V : E3 → G} {x : E3} (hw : w 2 = 0) (hV : DifferentiableAt ℝ V x) :
    directionalDeriv w V x = w 0 • partialDeriv 0 V x + w 1 • partialDeriv 1 V x := by
  have hsum : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    conv_lhs => rw [vec3_eq_sum' w]; rw [hw, zero_smul, add_zero]
  rw [directionalDeriv_def]; conv_lhs => rw [hsum]
  rw [map_add, map_smul, map_smul, ← partialDeriv_eq_fderiv hV, ← partialDeriv_eq_fderiv hV]

private lemma front_evolution_of_closure {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ} {t : ℝ}
    {U : Set E3} {f : ℝ → E2 → ℝ} {h : ℝ → E3 → ℝ} {v B : ℝ → E3 → E3}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hcl : flatInterface ⊆ closure U)
    (hI : I ∈ 𝓝 t) (ht : t ∈ I)
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hh : ContDiff ℝ 1 (Function.uncurry h))
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hSol : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I U h v B)
    (hkin : ∀ s ∈ I, ∀ y ∈ flatInterface,
      deriv (fun r ↦ f r (tangentialProj y)) s = ⟪v s y, frontNormal f s (tangentialProj y)⟫_ℝ)
    (hBn : ∀ y ∈ flatInterface, ⟪B t y, frontNormal f t (tangentialProj y)⟫_ℝ = 0)
    {x : E3} (hx : x ∈ flatInterface) :
    let x' := tangentialProj x; let n := frontNormal f t x'; let ψ := frontExtension χ a f
    deriv (fun s ↦ deriv (fun r ↦ f r x') s) t +
      2 * v t x 0 * tangentialTimePartial 0 f t x' +
      2 * v t x 1 * tangentialTimePartial 1 f t x' +
      (v t x 0 ^ 2 - (Real.exp (h t x))⁻¹ * B t x 0 ^ 2) * tangentialPartial2 0 0 (f t) x' +
      2 * (v t x 0 * v t x 1 - (Real.exp (h t x))⁻¹ * B t x 0 * B t x 1) *
        tangentialPartial2 0 1 (f t) x' +
      (v t x 1 ^ 2 - (Real.exp (h t x))⁻¹ * B t x 1 ^ 2) * tangentialPartial2 1 1 (f t) x' +
      ⟪logSoundSpeedSq γGas (h t x) • flattenedGrad ψ t (h t) x +
        (Real.exp (h t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x, n⟫_ℝ = 0 := by
  let x' := tangentialProj x; let n := frontNormal f t x'; let ψ := frontExtension χ a f
  have hmom := momentum_eq_on_flatInterface hχ ha hcl (hf.of_le (by norm_num)) hh hv hB hSol ht hx
  have hf_symm : tangentialPartial2 1 0 (f t) x' = tangentialPartial2 0 1 (f t) x' :=
    tangentialPartial2_symm (hf.comp (contDiff_const.prodMk contDiff_id)) 1 0 x'
  have hvd : Differentiable ℝ (Function.uncurry v) := hv.differentiable one_ne_zero
  have hBd : Differentiable ℝ (Function.uncurry B) := hB.differentiable one_ne_zero
  have hfd2 : ∀ i : Fin 2,
      ContDiff ℝ 1 (Function.uncurry fun s y' ↦ tangentialPartial i (f s) y') := fun i ↦ by
    rw [show (Function.uncurry fun s y' ↦ tangentialPartial i (f s) y') =
        fun p ↦ fderiv ℝ (Function.uncurry f) p (0, EuclideanSpace.single i 1) from
      funext fun ⟨s, y'⟩ ↦ by
        change tangentialPartial i (f s) y' = _
        have hsp := hasFDerivAt_space_of_uncurry ((hf.differentiable (by simp)) (s, y'))
        rw [tangentialPartial_eq_fderiv hsp.differentiableAt, hsp.fderiv]; rfl]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))
  have hn_t : HasDerivAt (fun s ↦ frontNormal f s x')
      (vec3 (-tangentialTimePartial 0 f t x') (-tangentialTimePartial 1 f t x') 0) t := by
    have hd : ∀ i : Fin 2, HasDerivAt (fun s ↦ tangentialPartial i (f s) x')
        (tangentialTimePartial i f t x') t := fun i ↦ by
      rw [← deriv_tangentialPartial_comm hf i t x']
      exact (hasDerivAt_time_of_uncurry
        ((hfd2 i).differentiable one_ne_zero (t, x'))).differentiableAt.hasDerivAt
    rw [show (fun s ↦ frontNormal f s x') = fun s ↦
        (-tangentialPartial 0 (f s) x') • EuclideanSpace.single 0 1 +
        (-tangentialPartial 1 (f s) x') • EuclideanSpace.single 1 1 +
        (1 : ℝ) • EuclideanSpace.single 2 1 from funext fun s ↦ by
      ext j; fin_cases j <;> simp [frontNormal_def, vec3_def]]
    refine ((((hd 0).neg.smul_const _).add ((hd 1).neg.smul_const _)).add
      (hasDerivAt_const t _)).congr_deriv ?_; ext j; fin_cases j <;> simp [vec3_def]
  have hf_tt : deriv (fun s ↦ deriv (fun r ↦ f r x') s) t =
      ⟪deriv (fun s ↦ v s x) t, n⟫_ℝ - v t x 0 * tangentialTimePartial 0 f t x' -
        v t x 1 * tangentialTimePartial 1 f t x' := by
    have hev : (fun s ↦ deriv (fun r ↦ f r x') s) =ᶠ[𝓝 t]
        fun s ↦ ⟪v s x, frontNormal f s x'⟫_ℝ := by
      filter_upwards [hI] with s hs using hkin s hs x hx
    have hvt := (hasDerivAt_time_of_uncurry (hvd (t, x))).differentiableAt.hasDerivAt
    rw [hev.deriv_eq, (hvt.inner ℝ hn_t).deriv, inner_eq_coord_sum' (v t x)]; simp [vec3_def]; ring
  have htan_inner : ∀ (W : E3 → E3) (hW : DifferentiableAt ℝ W x) (i : Fin 2),
      HasDerivAt (fun s : ℝ ↦ ⟪W (x + s • EuclideanSpace.single i.castSucc 1),
        frontNormal f t (x' + s • EuclideanSpace.single i 1)⟫_ℝ)
        (⟪partialDeriv i.castSucc W x, n⟫_ℝ - W x 0 * tangentialPartial2 i 0 (f t) x' -
          W x 1 * tangentialPartial2 i 1 (f t) x') 0 := fun W hW i ↦ by
    have hWl : HasDerivAt (fun s : ℝ ↦ W (x + s • EuclideanSpace.single i.castSucc 1))
        (partialDeriv i.castSucc W x) 0 := by
      simpa [← partialDeriv_eq_fderiv hW] using
        hasDerivAt_line (v := EuclideanSpace.single i.castSucc 1) hW
    have hnl : HasDerivAt (fun s : ℝ ↦ frontNormal f t (x' + s • EuclideanSpace.single i 1))
        (vec3 (-tangentialPartial2 i 0 (f t) x') (-tangentialPartial2 i 1 (f t) x') 0) 0 := by
      have hd : ∀ j : Fin 2, HasDerivAt
          (fun s : ℝ ↦ tangentialPartial j (f t) (x' + s • EuclideanSpace.single i 1))
          (tangentialPartial2 i j (f t) x') 0 := fun j ↦ by
        have hdj := (hasFDerivAt_space_of_uncurry
          ((hfd2 j).differentiable one_ne_zero (t, x'))).differentiableAt
        simpa [tangentialPartial2_def, ← tangentialPartial_eq_fderiv hdj] using
          hasDerivAt_line (v := EuclideanSpace.single i 1) hdj
      rw [show (fun s : ℝ ↦ frontNormal f t (x' + s • EuclideanSpace.single i 1)) = fun s ↦
          (-tangentialPartial 0 (f t) (x' + s • EuclideanSpace.single i 1)) •
            EuclideanSpace.single 0 1 +
          (-tangentialPartial 1 (f t) (x' + s • EuclideanSpace.single i 1)) •
            EuclideanSpace.single 1 1 +
          (1 : ℝ) • EuclideanSpace.single 2 1 from funext fun s ↦ by
        ext k; fin_cases k <;> simp [frontNormal_def, vec3_def]]
      refine ((((hd 0).neg.smul_const _).add ((hd 1).neg.smul_const _)).add
        (hasDerivAt_const 0 _)).congr_deriv ?_; ext k; fin_cases k <;> simp [vec3_def]
    refine (hWl.inner ℝ hnl).congr_deriv ?_
    simp only [add_zero, zero_smul, inner_eq_coord_sum' (W x), vec3_zero, vec3_one, vec3_two]; ring
  have hshift_mem : ∀ (i : Fin 2) (s : ℝ),
      x + s • EuclideanSpace.single i.castSucc 1 ∈ flatInterface ∧
      tangentialProj (x + s • EuclideanSpace.single i.castSucc 1) =
        x' + s • EuclideanSpace.single i 1 := fun i s ↦
    ⟨by fin_cases i <;> simp [mem_flatInterface, mem_flatInterface.mp hx],
     by ext j; fin_cases i <;> fin_cases j <;> simp [x', tangentialProj_def]⟩
  have hf_tx : ∀ i : Fin 2, tangentialTimePartial i f t x' =
      ⟪partialDeriv i.castSucc (v t) x, n⟫_ℝ - v t x 0 * tangentialPartial2 i 0 (f t) x' -
        v t x 1 * tangentialPartial2 i 1 (f t) x' := fun i ↦ by
    rw [tangentialTimePartial_def, tangentialPartial_def, show
      (fun s : ℝ ↦ deriv (fun r ↦ f r (x' + s • EuclideanSpace.single i 1)) t) =
      fun s : ℝ ↦ ⟪v t (x + s • EuclideanSpace.single i.castSucc 1),
        frontNormal f t (x' + s • EuclideanSpace.single i 1)⟫_ℝ from funext fun s ↦ by
      simpa [(hshift_mem i s).2] using hkin t ht _ (hshift_mem i s).1]
    exact (htan_inner (v t) (hasFDerivAt_space_of_uncurry (hvd (t, x))).differentiableAt i).deriv
  have hB_tx : ∀ i : Fin 2, 0 =
      ⟪partialDeriv i.castSucc (B t) x, n⟫_ℝ - B t x 0 * tangentialPartial2 i 0 (f t) x' -
        B t x 1 * tangentialPartial2 i 1 (f t) x' := fun i ↦ by
    have hd :=
      (htan_inner (B t) (hasFDerivAt_space_of_uncurry (hBd (t, x))).differentiableAt i).deriv
    rwa [show (fun s : ℝ ↦ ⟪B t (x + s • EuclideanSpace.single i.castSucc 1),
        frontNormal f t (x' + s • EuclideanSpace.single i 1)⟫_ℝ) = fun _ ↦ 0 from
      funext fun s ↦ by simpa [(hshift_mem i s).2] using hBn _ (hshift_mem i s).1,
      deriv_const] at hd
  have hv_dir := directionalDeriv_of_two_eq_zero
    (modifiedVel_two_flatInterface_eq_zero hχ ha hx (hkin t ht x hx))
    (hasFDerivAt_space_of_uncurry (hvd (t, x))).differentiableAt
  have hB_dir := directionalDeriv_of_two_eq_zero
    (modifiedMag_two_flatInterface_eq_zero hχ ha hx (hBn x hx))
    (hasFDerivAt_space_of_uncurry (hBd (t, x))).differentiableAt
  have hmom_n : ⟪deriv (fun s ↦ v s x) t, n⟫_ℝ +
      ⟪directionalDeriv (modifiedVel ψ t (v t) x) (v t) x, n⟫_ℝ +
      ⟪logSoundSpeedSq γGas (h t x) • flattenedGrad ψ t (h t) x +
        (Real.exp (h t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x, n⟫_ℝ =
      (Real.exp (h t x))⁻¹ * ⟪directionalDeriv (modifiedMag ψ t (B t) x) (B t) x, n⟫_ℝ := by
    simpa only [inner_add_left, inner_smul_left, RCLike.conj_to_real, add_assoc] using
      congr_arg (fun w ↦ ⟪w, n⟫_ℝ) hmom
  have hv0 := hf_tx 0; have hv1 := hf_tx 1; have hB0 := hB_tx 0; have hB1 := hB_tx 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one, hf_symm] at hv0 hv1 hB0 hB1
  dsimp only [x', n, ψ] at hmom_n hf_tt hv0 hv1 hB0 hB1 ⊢
  rw [hv_dir, hB_dir] at hmom_n
  simp only [modifiedVel_zero_coord, modifiedVel_one_coord, modifiedMag_zero_coord,
    modifiedMag_one_coord, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hmom_n ⊢
  rw [hf_tt]
  linarith [hmom_n, congr_arg (v t x 0 * ·) hv0, congr_arg (v t x 1 * ·) hv1,
    congr_arg ((Real.exp (h t x))⁻¹ * B t x 0 * ·) hB0,
    congr_arg ((Real.exp (h t x))⁻¹ * B t x 1 * ·) hB1]

/-- Upper-side second-order boundary evolution equation for the discontinuity front $f$ on
$\Gamma$. -/
theorem flattened_front_evolution_upper {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ} {t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hI : I ∈ 𝓝 t) (ht : t ∈ I)
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hhPos : ContDiff ℝ 1 (Function.uncurry hPos))
    (hvPos : ContDiff ℝ 1 (Function.uncurry vPos)) (hBPos : ContDiff ℝ 1 (Function.uncurry BPos))
    (hUpper : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I upperHalfSpace hPos vPos BPos)
    (hKH : ∀ s ∈ I, SatisfiesFlattenedKHBoundary γGas f s hPos hNeg vPos vNeg BPos BNeg)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatInterface) :
    let x' := tangentialProj x; let n := frontNormal f t x'; let ψ := frontExtension χ a f
    deriv (fun s ↦ deriv (fun r ↦ f r x') s) t +
      2 * vPos t x 0 * tangentialTimePartial 0 f t x' +
      2 * vPos t x 1 * tangentialTimePartial 1 f t x' +
      (vPos t x 0 ^ 2 - (Real.exp (hPos t x))⁻¹ * BPos t x 0 ^ 2) *
        tangentialPartial2 0 0 (f t) x' +
      2 * (vPos t x 0 * vPos t x 1 - (Real.exp (hPos t x))⁻¹ * BPos t x 0 * BPos t x 1) *
        tangentialPartial2 0 1 (f t) x' +
      (vPos t x 1 ^ 2 - (Real.exp (hPos t x))⁻¹ * BPos t x 1 ^ 2) *
        tangentialPartial2 1 1 (f t) x' +
      ⟪logSoundSpeedSq γGas (hPos t x) • flattenedGrad ψ t (hPos t) x +
        (Real.exp (hPos t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖BPos t y‖ ^ 2 / 2) x, n⟫_ℝ = 0 :=
  front_evolution_of_closure hχ ha flatInterface_subset_closure_upperHalfSpace hI ht hf hhPos
    hvPos hBPos hUpper (fun s hs y hy ↦ (hKH s hs y hy).1)
    (fun y hy ↦ (hKH t ht y hy).2.2.2.1) hx

/-- Lower-side second-order boundary evolution equation for the discontinuity front $f$ on
$\Gamma$. -/
theorem flattened_front_evolution_lower {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ} {t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hI : I ∈ 𝓝 t) (ht : t ∈ I)
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hhNeg : ContDiff ℝ 1 (Function.uncurry hNeg))
    (hvNeg : ContDiff ℝ 1 (Function.uncurry vNeg)) (hBNeg : ContDiff ℝ 1 (Function.uncurry BNeg))
    (hLower : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I lowerHalfSpace hNeg vNeg BNeg)
    (hKH : ∀ s ∈ I, SatisfiesFlattenedKHBoundary γGas f s hPos hNeg vPos vNeg BPos BNeg)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatInterface) :
    let x' := tangentialProj x; let n := frontNormal f t x'; let ψ := frontExtension χ a f
    deriv (fun s ↦ deriv (fun r ↦ f r x') s) t +
      2 * vNeg t x 0 * tangentialTimePartial 0 f t x' +
      2 * vNeg t x 1 * tangentialTimePartial 1 f t x' +
      (vNeg t x 0 ^ 2 - (Real.exp (hNeg t x))⁻¹ * BNeg t x 0 ^ 2) *
        tangentialPartial2 0 0 (f t) x' +
      2 * (vNeg t x 0 * vNeg t x 1 - (Real.exp (hNeg t x))⁻¹ * BNeg t x 0 * BNeg t x 1) *
        tangentialPartial2 0 1 (f t) x' +
      (vNeg t x 1 ^ 2 - (Real.exp (hNeg t x))⁻¹ * BNeg t x 1 ^ 2) *
        tangentialPartial2 1 1 (f t) x' +
      ⟪logSoundSpeedSq γGas (hNeg t x) • flattenedGrad ψ t (hNeg t) x +
        (Real.exp (hNeg t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖BNeg t y‖ ^ 2 / 2) x, n⟫_ℝ = 0 :=
  front_evolution_of_closure hχ ha flatInterface_subset_closure_lowerHalfSpace hI ht hf hhNeg
    hvNeg hBNeg hLower
    (fun s hs y hy ↦ by
      have h1 := (hKH s hs y hy).1; have h2 := (hKH s hs y hy).2.2.1
      rw [interfaceJump_def] at h2; linarith)
    (fun y hy ↦ (hKH t ht y hy).2.2.2.2) hx

/-- Repaired averaged front-evolution equation obtained by averaging the upper and lower boundary
evolution equations on $\Gamma$, with mixed tangential coefficient
$(v_1^+ v_2^+ + v_1^- v_2^-) \partial_{12}^2 f - (e^{-h^+} B_1^+ B_2^+ + e^{-h^-} B_1^- B_2^-)
\partial_{12}^2 f$. -/
theorem flattened_front_evolution_avg {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ} {t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hI : I ∈ 𝓝 t) (ht : t ∈ I)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hhPos : ContDiff ℝ 1 (Function.uncurry hPos)) (hvPos : ContDiff ℝ 1 (Function.uncurry vPos))
    (hBPos : ContDiff ℝ 1 (Function.uncurry BPos))
    (hhNeg : ContDiff ℝ 1 (Function.uncurry hNeg)) (hvNeg : ContDiff ℝ 1 (Function.uncurry vNeg))
    (hBNeg : ContDiff ℝ 1 (Function.uncurry BNeg))
    (hUpper : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I upperHalfSpace hPos vPos BPos)
    (hLower : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I lowerHalfSpace hNeg vNeg BNeg)
    (hKH : ∀ s ∈ I, SatisfiesFlattenedKHBoundary γGas f s hPos hNeg vPos vNeg BPos BNeg)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatInterface) :
    let x' := tangentialProj x; let n := frontNormal f t x'; let ψ := frontExtension χ a f
    deriv (fun s ↦ deriv (fun r ↦ f r x') s) t +
      (vPos t x 0 + vNeg t x 0) * tangentialTimePartial 0 f t x' +
      (vPos t x 1 + vNeg t x 1) * tangentialTimePartial 1 f t x' +
      (1 / 2 : ℝ) * ⟪logSoundSpeedSq γGas (hPos t x) • flattenedGrad ψ t (hPos t) x +
        logSoundSpeedSq γGas (hNeg t x) • flattenedGrad ψ t (hNeg t) x, n⟫_ℝ +
      (1 / 2 : ℝ) * ⟪(Real.exp (hPos t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖BPos t y‖ ^ 2 / 2) x +
        (Real.exp (hNeg t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖BNeg t y‖ ^ 2 / 2) x, n⟫_ℝ +
      (1 / 2 : ℝ) * (vPos t x 0 ^ 2 + vNeg t x 0 ^ 2) * tangentialPartial2 0 0 (f t) x' +
      (vPos t x 0 * vPos t x 1 + vNeg t x 0 * vNeg t x 1) * tangentialPartial2 0 1 (f t) x' +
      (1 / 2 : ℝ) * (vPos t x 1 ^ 2 + vNeg t x 1 ^ 2) * tangentialPartial2 1 1 (f t) x' -
      (1 / 2 : ℝ) * ((Real.exp (hPos t x))⁻¹ * BPos t x 0 ^ 2 +
        (Real.exp (hNeg t x))⁻¹ * BNeg t x 0 ^ 2) * tangentialPartial2 0 0 (f t) x' -
      ((Real.exp (hPos t x))⁻¹ * BPos t x 0 * BPos t x 1 +
        (Real.exp (hNeg t x))⁻¹ * BNeg t x 0 * BNeg t x 1) * tangentialPartial2 0 1 (f t) x' -
      (1 / 2 : ℝ) * ((Real.exp (hPos t x))⁻¹ * BPos t x 1 ^ 2 +
        (Real.exp (hNeg t x))⁻¹ * BNeg t x 1 ^ 2) * tangentialPartial2 1 1 (f t) x' = 0 := by
  have hUp := flattened_front_evolution_upper hχ ha hI ht hf hhPos hvPos hBPos hUpper hKH hx
  have hLow := flattened_front_evolution_lower hχ ha hI ht hf hhNeg hvNeg hBNeg hLower hKH hx
  dsimp only at hUp hLow ⊢; simp only [inner_add_left] at hUp hLow ⊢; linarith

/-- Smooth, strictly positive-density compressible MHD current-vortex-sheet solution satisfying all
standing physical and regularity assumptions ($\gamma > 1$, $\rho^\pm > 0$, $|f| < 1$, admissible
cutoff $\chi$, classical/flattened bulk MHD equations, and Rankine–Hugoniot tangential-discontinuity
boundary conditions) on which the literal printed mixed-derivative term
$(v_1^+ v_2^+ + v_1^- v_2^-) v_1^- v_2^- \partial_{12}^2 f$ yields a nonzero residual in the
averaged front-evolution equation. -/
theorem exists_smooth_mhd_counterexample_printed_front_evolution :
    ∃ (γGas a : ℝ) (χ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ρPos ρNeg hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (uPos uNeg HPos HNeg vPos vNeg BPos BNeg :
        ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      1 < γGas ∧ 0 ≤ a ∧ a ≤ 1 ∧ IsAdmissibleCutoff χ ∧
      ContDiff ℝ ∞ (Function.uncurry f) ∧ (∀ t x', |f t x'| < 1) ∧
      ContDiff ℝ ∞ (Function.uncurry ρPos) ∧ ContDiff ℝ ∞ (Function.uncurry ρNeg) ∧
      ContDiff ℝ ∞ (Function.uncurry uPos) ∧ ContDiff ℝ ∞ (Function.uncurry uNeg) ∧
      ContDiff ℝ ∞ (Function.uncurry HPos) ∧ ContDiff ℝ ∞ (Function.uncurry HNeg) ∧
      hPos = flatteningPullback χ a f (fun t z ↦ Real.log (ρPos t z)) ∧
      hNeg = flatteningPullback χ a f (fun t z ↦ Real.log (ρNeg t z)) ∧
      vPos = flatteningPullback χ a f uPos ∧ vNeg = flatteningPullback χ a f uNeg ∧
      BPos = flatteningPullback χ a f HPos ∧ BNeg = flatteningPullback χ a f HNeg ∧
      (∀ t x, 0 < ρPos t x ∧ 0 < ρNeg t x) ∧
      (∀ t, IsClassicalMHDSolutionOn (fun ρ ↦ ρ ^ γGas) {t}
        (movingUpperDomain f t) ρPos uPos HPos) ∧
      (∀ t, IsClassicalMHDSolutionOn (fun ρ ↦ ρ ^ γGas) {t}
        (movingLowerDomain f t) ρNeg uNeg HNeg) ∧
      (∀ t, SatisfiesKHBoundary (fun ρ ↦ ρ ^ γGas) f t ρPos ρNeg uPos uNeg HPos HNeg) ∧
      IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) univ upperHalfSpace hPos vPos BPos ∧
      IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) univ lowerHalfSpace hNeg vNeg BNeg ∧
      (∀ t, SatisfiesFlattenedKHBoundary γGas f t hPos hNeg vPos vNeg BPos BNeg) ∧
      let x : EuclideanSpace ℝ (Fin 3) := vec3 0 0 0
      let x' := tangentialProj x; let n := frontNormal f 0 x'; let ψ := frontExtension χ a f
      deriv (fun s ↦ deriv (fun r ↦ f r x') s) 0 +
        (vPos 0 x 0 + vNeg 0 x 0) * tangentialTimePartial 0 f 0 x' +
        (vPos 0 x 1 + vNeg 0 x 1) * tangentialTimePartial 1 f 0 x' +
        (1 / 2 : ℝ) * ⟪logSoundSpeedSq γGas (hPos 0 x) • flattenedGrad ψ 0 (hPos 0) x +
          logSoundSpeedSq γGas (hNeg 0 x) • flattenedGrad ψ 0 (hNeg 0) x, n⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪(Real.exp (hPos 0 x))⁻¹ • flattenedGrad ψ 0 (fun y ↦ ‖BPos 0 y‖ ^ 2 / 2) x +
            (Real.exp (hNeg 0 x))⁻¹ • flattenedGrad ψ 0 (fun y ↦ ‖BNeg 0 y‖ ^ 2 / 2) x, n⟫_ℝ +
        (1 / 2 : ℝ) * (vPos 0 x 0 ^ 2 + vNeg 0 x 0 ^ 2) * tangentialPartial2 0 0 (f 0) x' +
        (vPos 0 x 0 * vPos 0 x 1 + vNeg 0 x 0 * vNeg 0 x 1) *
          (vNeg 0 x 0 * vNeg 0 x 1) * tangentialPartial2 0 1 (f 0) x' +
        (1 / 2 : ℝ) * (vPos 0 x 1 ^ 2 + vNeg 0 x 1 ^ 2) * tangentialPartial2 1 1 (f 0) x' -
        (1 / 2 : ℝ) * ((Real.exp (hPos 0 x))⁻¹ * BPos 0 x 0 ^ 2 +
          (Real.exp (hNeg 0 x))⁻¹ * BNeg 0 x 0 ^ 2) * tangentialPartial2 0 0 (f 0) x' -
        ((Real.exp (hPos 0 x))⁻¹ * BPos 0 x 0 * BPos 0 x 1 +
          (Real.exp (hNeg 0 x))⁻¹ * BNeg 0 x 0 * BNeg 0 x 1) *
          tangentialPartial2 0 1 (f 0) x' -
        (1 / 2 : ℝ) * ((Real.exp (hPos 0 x))⁻¹ * BPos 0 x 1 ^ 2 +
          (Real.exp (hNeg 0 x))⁻¹ * BNeg 0 x 1 ^ 2) * tangentialPartial2 1 1 (f 0) x' ≠ 0 := by
  obtain ⟨χ, hχ⟩ := exists_isAdmissibleCutoff
  let f : ℝ → E2 → ℝ := fun t x' ↦ (1 / 2 : ℝ) * Real.cos (x' 0 + x' 1 - 3 * t)
  let ρc : ℝ → E3 → ℝ := fun _ _ ↦ 1; let hc : ℝ → E3 → ℝ := fun _ _ ↦ 0
  let vc : ℝ → E3 → E3 := fun _ _ ↦ vec3 2 1 0; let Bc : ℝ → E3 → E3 := fun _ _ ↦ vec3 1 (-1) 0
  have hf_dt : ∀ t x', deriv (fun s ↦ f s x') t =
      (3 / 2 : ℝ) * Real.sin (x' 0 + x' 1 - 3 * t) := fun t x' ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (x' 0 + x' 1) - 3 * s) (0 - 3 * 1) t :=
      (hasDerivAt_const t (x' 0 + x' 1)).sub ((hasDerivAt_id t).const_mul 3)
    have hc_d := ((Real.hasDerivAt_cos (x' 0 + x' 1 - 3 * t)).comp t hlin).const_mul (1 / 2 : ℝ)
    change HasDerivAt (fun s : ℝ ↦ f s x') _ t at hc_d; rw [hc_d.deriv]; ring
  have hf_dx : ∀ (i : Fin 2) t x', tangentialPartial i (f t) x' =
      -(1 / 2 : ℝ) * Real.sin (x' 0 + x' 1 - 3 * t) := fun i t x' ↦ by
    rw [tangentialPartial_def, show (fun s : ℝ ↦ f t (x' + s • EuclideanSpace.single i 1)) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((x' 0 + x' 1 - 3 * t) + s) from funext fun s ↦ by
      fin_cases i
      · exact congrArg (fun u ↦ (1 / 2 : ℝ) * Real.cos u) (by simp; ring)
      · exact congrArg (fun u ↦ (1 / 2 : ℝ) * Real.cos u) (by simp; ring)]
    have hlin : HasDerivAt (fun s : ℝ ↦ (x' 0 + x' 1 - 3 * t) + s) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (x' 0 + x' 1 - 3 * t)).add (hasDerivAt_id 0)
    have hc_d := ((Real.hasDerivAt_cos _).comp 0 hlin).const_mul (1 / 2 : ℝ)
    change HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((x' 0 + x' 1 - 3 * t) + s)) _ 0 at hc_d
    rw [hc_d.deriv]; simp
  have hclass : ∀ (t : ℝ) (U : Set E3),
      IsClassicalMHDSolutionOn (fun ρ : ℝ ↦ ρ ^ (2 : ℝ)) {t} U ρc vc Bc := fun _ _ _ _ z _ ↦ by
    unfold ρc vc Bc
    refine ⟨by simp, by simp, ?_, ?_, by simp⟩
    · ext i; simp [spatialGrad_def, tensorFluxDiv_def]
    · ext i; fin_cases i <;> simp [spatialCurl_def]
  have hflat : ∀ (U : Set E3),
      IsFlattenedMHDSolutionOn 2 (frontExtension χ (1 / 2) f) univ U hc vc Bc := fun _ _ _ _ _ ↦ by
    unfold hc vc Bc; simp
  refine ⟨2, 1 / 2, χ, f, ρc, ρc, hc, hc, vc, vc, Bc, Bc, vc, vc, Bc, Bc,
    by norm_num, by norm_num, by norm_num, hχ, ?_, ?_,
    contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    contDiff_const, contDiff_const,
    by ext t x; simp [hc, ρc],
    by ext t x; simp [hc, ρc],
    rfl, rfl, rfl, rfl,
    fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩, fun t ↦ hclass t _, fun t ↦ hclass t _,
    ?_, hflat _, hflat _, ?_, ?_⟩
  · exact contDiff_const.mul (Real.contDiff_cos.comp
      ((((contDiff_piLp_apply 2 (i := 0)).comp contDiff_snd).add
        ((contDiff_piLp_apply 2 (i := 1)).comp contDiff_snd)).sub
        (contDiff_const.mul contDiff_fst)))
  · intro t x'; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.abs_cos_le_one (x' 0 + x' 1 - 3 * t)]
  · intro t; rw [satisfiesKHBoundary_def]; intro y _; dsimp only [ρc, vc, Bc]
    simp only [frontNormal_def, inner_eq_coord_sum', hf_dt, hf_dx, totalPressure_apply,
      vec3_zero, vec3_one, vec3_two]
    exact ⟨by ring, by simp, by simp, by ring, by ring⟩
  · intro t; rw [satisfiesFlattenedKHBoundary_def]; intro y _; dsimp only [hc, vc, Bc]
    simp only [frontNormal_def, inner_eq_coord_sum', hf_dt, hf_dx, vec3_zero, vec3_one, vec3_two]
    exact ⟨by ring, by simp, by simp, by ring, by ring⟩
  · dsimp only [hc, vc, Bc]
    have hx' : tangentialProj (vec3 0 0 0) = 0 := by
      ext i; fin_cases i <;> simp [tangentialProj_def]
    have hdtt : deriv (fun s ↦ deriv (fun r ↦ f r 0) s) 0 = -9 / 2 := by
      rw [show (fun s ↦ deriv (fun r ↦ f r 0) s) = fun s ↦ (3 / 2 : ℝ) * Real.sin (-3 * s) from
        funext fun s ↦ by simp [hf_dt]]
      have hlin : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3 * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (-3)
      have hs_d := ((Real.hasDerivAt_sin (-3 * (0 : ℝ))).comp 0 hlin).const_mul (3 / 2 : ℝ)
      change HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * Real.sin (-3 * s)) _ 0 at hs_d
      rw [hs_d.deriv]; simp; ring
    have hdtx : ∀ i : Fin 2, tangentialTimePartial i f 0 0 = 3 / 2 := fun i ↦ by
      rw [tangentialTimePartial_def, tangentialPartial_def, show
        (fun s : ℝ ↦ deriv (fun r ↦ f r (0 + s • EuclideanSpace.single i 1)) 0) =
        fun s : ℝ ↦ (3 / 2 : ℝ) * Real.sin s from funext fun s ↦ by fin_cases i <;> simp [hf_dt],
        ((Real.hasDerivAt_sin 0).const_mul (3 / 2 : ℝ)).deriv, Real.cos_zero]; ring
    have hdxx : ∀ i j : Fin 2, tangentialPartial2 i j (f 0) 0 = -1 / 2 := fun i j ↦ by
      rw [tangentialPartial2_def, tangentialPartial_def, show
        (fun s : ℝ ↦ tangentialPartial j (f 0) (0 + s • EuclideanSpace.single i 1)) =
        fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.sin s from funext fun s ↦ by fin_cases i <;> simp [hf_dx],
        ((Real.hasDerivAt_sin 0).const_mul (-(1 / 2 : ℝ))).deriv, Real.cos_zero]; ring
    rw [hx', hdtt, hdtx 0, hdtx 1, hdxx 0 0, hdxx 0 1, hdxx 1 1]
    simp [flattenedGrad_const]; norm_num

/-! ### 2. Space-Time and Flattened Convective Operators -/

/-- Space-time convective derivative $(\partial_t + w \cdot \nabla)\Phi(t, x)$. -/
def convectiveOp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (w : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : G :=
  deriv (fun s ↦ Φ s x) t + directionalDeriv (w t x) (Φ t) x

/-- Flattened convective derivative $(\partial_t + \breve{v} \cdot \nabla)\Phi(t, x)$. -/
def flattenedConvectiveOp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : G :=
  convectiveOp (fun s y ↦ modifiedVel ψ s (v s) y) Φ t x

lemma convectiveOp_def {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (w : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    convectiveOp w Φ t x = deriv (fun s ↦ Φ s x) t + directionalDeriv (w t x) (Φ t) x := rfl
@[simp, grind =] lemma convectiveOp_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (w : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    convectiveOp w Φ t x = deriv (fun s ↦ Φ s x) t + directionalDeriv (w t x) (Φ t) x := rfl
lemma flattenedConvectiveOp_def {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flattenedConvectiveOp ψ v Φ t x = convectiveOp (fun s y ↦ modifiedVel ψ s (v s) y) Φ t x :=
  rfl
@[simp, grind =] lemma flattenedConvectiveOp_apply {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flattenedConvectiveOp ψ v Φ t x =
      deriv (fun s ↦ Φ s x) t + directionalDeriv (modifiedVel ψ t (v t) x) (Φ t) x := rfl

end Papers.arxiv_2504_18303
