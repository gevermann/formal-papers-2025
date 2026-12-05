module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.LangevinFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ULD Taylor Remainder Definitions, FTC Identities, and Iterated Integrals

This module formalizes the stochastic Taylor expansions of order 1, 2, and 3 for the
underdamped Langevin diffusion (`thm:ULD_taylor_expansion`, Appendix C of `arXiv:2508.16485v1`),
together with third-derivative symmetry under `(A.4)`, fundamental theorem of calculus identities
along continuous-velocity paths, shifted `SolvesULD` integral equations, deterministic polynomial
time-integral identities, remainder terms `uldRemX1`–`uldRemX3` and `uldRemV1`–`uldRemV3`, and
iterated-integral measurability lemmas, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».HasPotentialA4.thirdDeriv_symm`: symmetry of `thirdDeriv f` under
  `(A.4)`.
* `Papers.«arxiv-2508.16485».gradient_eq_add_integral_hessian`,
  `Papers.«arxiv-2508.16485».hessian_apply_eq_add_integral_thirdDeriv`: FTC identities along
  paths satisfying `x r = x t₀ + ∫ s in t₀..r, v s`.
* `Papers.«arxiv-2508.16485».SolvesULD.pos_sub_eq`,
  `Papers.«arxiv-2508.16485».SolvesULD.vel_sub_eq`: shifted ULD integral equations on `[t₀, t₁]`.
* `Papers.«arxiv-2508.16485».uldRemX1`, `uldRemX2`, `uldRemX3`, `uldRemV1`, `uldRemV2`,
  `uldRemV3`: ULD Taylor remainder terms (`eq:ULD_position_remainder_expansion_1`–`3`,
  `eq:ULD_momentum_remainder_expansion_1`–`3`).
* `Papers.«arxiv-2508.16485».uld_pos_expansion_1`, `uld_pos_expansion_2`, `uld_pos_expansion_3`,
  `uld_vel_expansion_1`, `uld_vel_expansion_2`, `uld_vel_expansion_3` (and `uldPos_expansion_*`,
  `uldVel_expansion_*`): all six `thm:ULD_taylor_expansion` identities.
* `Papers.«arxiv-2508.16485».measurable_uldRemX1`–`3`, `measurable_uldRemV1`–`3`, and
  `aestronglyMeasurable_uldRemX1`–`3`, `aestronglyMeasurable_uldRemV1`–`3`: measurability of the
  six remainders.

## Source correspondence

* `thm:ULD_taylor_expansion`, `eq:ULD_position_expansion_1`–`eq:ULD_position_expansion_3`,
  `eq:ULD_momentum_expansion_1`–`eq:ULD_momentum_expansion_3`,
  `eq:ULD_position_remainder_expansion_1`–`eq:ULD_position_remainder_expansion_3`, and
  `eq:ULD_momentum_remainder_expansion_1`–`eq:ULD_momentum_remainder_expansion_3` in Section C of
  `arXiv:2508.16485v1`.

## Formalization notes

* `eq:ULD_position_expansion_2` (line 1366): the compiled manuscript prints
  `- (1 / 2) h_n^2 (-γ v_{t_n} - u ∇ f(x_{t_n}))`, whereas the exact expansion requires
  `+ (1 / 2) h_n^2 (-γ v_{t_n} - u ∇ f(x_{t_n}))` (consistent with `eq:ULD_position_expansion_3`
  and `eq:QUICSORT_position_expansion_2`); formalized with `+`.
* `eq:ULD_momentum_expansion_3` (line 1383): the compiled manuscript prints
  `- u^2 ∇ f(x_{t_n}) ∇ f(x_{t_n})`, whereas the exact expansion requires
  `+ u^2 ∇^2 f(x_{t_n}) ∇ f(x_{t_n})` (`+ u ^ 2 • hessian f x (gradient f x)`); formalized with
  the repaired `+ u^2 ∇^2 f(x) ∇ f(x)` term.
* `eq:ULD_position_remainder_expansion_2` (line 1393, `uldRemX2`): the compiled manuscript prints
  inner upper limit `t_{n+1}` in `γ u ∫∫∫ ∇ f(x_{r_3}) dr_3 dr_2 dr_1`, whereas substituting
  `v_{r_2}` yields upper limit `r_2` (consistent with the `(1 / 6) h_n^3` bound in
  `thm:ULD_remainder_bounds`); formalized with inner upper limit `r₂`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory Real Set Filter
open scoped BigOperators Topology

/-! ### Regularity, Symmetry of `thirdDeriv`, and FTC Identities along Velocity Paths -/

section PotentialRegularityAndFTC

variable {d : ℕ}

/-- Under `(A.2)`, `gradient f` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem HasPotentialA2.continuous_gradient {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) : Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ ha2.nonneg]
    exact ha2.lipschitz x y).continuous

/-- Under `(A.3)`, `gradient f` is continuous. -/
theorem HasPotentialA3.continuous_gradient {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) : Continuous (gradient f) :=
  ha3.differentiable_gradient.continuous

/-- Under `(A.3)`, `hessian f` is continuous. -/
theorem HasPotentialA3.continuous_hessian {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) : Continuous (hessian f) := ha3.lipschitzWith_hessian.continuous

/-- Under `(A.4)`, `gradient f` is continuous. -/
theorem HasPotentialA4.continuous_gradient {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) : Continuous (gradient f) :=
  ha4.differentiable_gradient.continuous

/-- Under `(A.4)`, `hessian f` is continuous. -/
theorem HasPotentialA4.continuous_hessian {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) : Continuous (hessian f) := ha4.differentiable_hessian.continuous

/-- Under `(A.4)`, `thirdDeriv f` is continuous. -/
theorem HasPotentialA4.continuous_thirdDeriv {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) : Continuous (thirdDeriv f) :=
  ha4.lipschitzWith_thirdDeriv.continuous

/-- Under `(A.4)`, `gradient f` is `C²` (`ContDiff ℝ 2 (gradient f)`). -/
theorem HasPotentialA4.contDiff_two_gradient {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) : ContDiff ℝ 2 (gradient f) := by
  have hcont_t : Continuous (thirdDeriv f) := ha4.continuous_thirdDeriv
  have hfd_t : fderiv ℝ (hessian f) = thirdDeriv f := by ext x v u i; rw [thirdDeriv_apply]
  have hc1_hess : ContDiff ℝ 1 (hessian f) :=
    contDiff_one_iff_fderiv.mpr ⟨ha4.differentiable_hessian, by simpa only [hfd_t]⟩
  have hfd_g : fderiv ℝ (gradient f) = hessian f := by ext x v i; rw [hessian_apply]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  exact ⟨ha4.differentiable_gradient, by simp, by simpa only [hfd_g]⟩

/-- Symmetry of the third derivative `thirdDeriv f x v u = thirdDeriv f x u v` under `(A.4)`. -/
theorem HasPotentialA4.thirdDeriv_symm {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (x v u : EuclideanSpace ℝ (Fin d)) :
    thirdDeriv f x v u = thirdDeriv f x u v := by
  have hsymm := ha4.contDiff_two_gradient.contDiffAt (x := x).isSymmSndFDerivAt (by simp)
  have hfd : hessian f = fderiv ℝ (gradient f) := by ext y w i; rw [hessian_apply]
  rw [thirdDeriv_apply, thirdDeriv_apply, hfd]; exact hsymm.eq v u

private lemma continuousOn.intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {t₀ t₁ r : ℝ} (hg : ContinuousOn g (Icc t₀ t₁)) (hr : r ∈ Icc t₀ t₁) :
    IntervalIntegrable g volume t₀ r :=
  (hg.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable

private lemma hasDerivAt_of_eq_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x v : ℝ → E} {t₀ t₁ s : ℝ}
    (hv : ContinuousOn v (Icc t₀ t₁)) (hxv : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ u in t₀..r, v u)
    (hs : s ∈ Ioo t₀ t₁) : HasDerivAt x (v s) s := by
  have hv_int := continuousOn.intervalIntegrable_Icc hv (Ioo_subset_Icc_self hs)
  have hmeas : StronglyMeasurableAtFilter v (𝓝 s) :=
    (hv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hderiv : HasDerivAt (fun r ↦ x t₀ + ∫ u in t₀..r, v u) (v s) s :=
    (intervalIntegral.integral_hasDerivAt_right hv_int hmeas
      (hv.continuousAt (Icc_mem_nhds hs.1 hs.2))).const_add (x t₀)
  exact hderiv.congr_of_eventuallyEq <| eventually_nhds_iff.mpr
    ⟨Ioo t₀ t₁, fun y hy ↦ hxv y (Ioo_subset_Icc_self hy), isOpen_Ioo, hs⟩

/-- Fundamental theorem of calculus for `gradient f (x r)` along a path
`x r = x t₀ + ∫ s in t₀..r, v s` under `(A.3)`. -/
theorem gradient_eq_add_integral_hessian {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) {t₀ t₁ : ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hxv : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s) {r : ℝ} (hr : r ∈ Icc t₀ t₁) :
    gradient f (x r) = gradient f (x t₀) + ∫ s in t₀..r, hessian f (x s) (v s) := by
  have hsub : Icc t₀ r ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr.2
  have hg'_c : ContinuousOn (fun s ↦ hessian f (x s) (v s)) (Icc t₀ r) :=
    (ha3.continuous_hessian.comp_continuousOn (hx.mono hsub)).clm_apply (hv.mono hsub)
  have hderiv : ∀ s ∈ Ioo t₀ r,
      HasDerivWithinAt (fun s ↦ gradient f (x s)) (hessian f (x s) (v s)) (Ioi s) s := by
    intro s hs
    have hx_d := hasDerivAt_of_eq_add_integral hv hxv ⟨hs.1, hs.2.trans_le hr.2⟩
    have hf_d : HasFDerivAt (gradient f) (hessian f (x s)) (x s) := by
      rw [hessian_def]; exact (ha3.differentiable_gradient (x s)).hasFDerivAt
    exact (hf_d.comp_hasDerivAt s hx_d).hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1
    (ha3.continuous_gradient.comp_continuousOn (hx.mono hsub)) hderiv
    (hg'_c.mono (by rw [uIcc_of_le hr.1])).intervalIntegrable
  rw [hftc]; dsimp only [Function.comp_def]; abel

/-- Fundamental theorem of calculus for `hessian f (x r) w` along a path
`x r = x t₀ + ∫ s in t₀..r, v s` under `(A.4)`. -/
theorem hessian_apply_eq_add_integral_thirdDeriv {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) {t₀ t₁ : ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hxv : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s)
    {r : ℝ} (hr : r ∈ Icc t₀ t₁) (w : EuclideanSpace ℝ (Fin d)) :
    hessian f (x r) w = hessian f (x t₀) w + ∫ s in t₀..r, thirdDeriv f (x s) (v s) w := by
  have hsub : Icc t₀ r ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr.2
  have hh_c : ContinuousOn (fun s ↦ hessian f (x s) w) (Icc t₀ r) :=
    (ha4.continuous_hessian.comp_continuousOn (hx.mono hsub)).clm_apply continuousOn_const
  have hh'_c : ContinuousOn (fun s ↦ thirdDeriv f (x s) (v s) w) (Icc t₀ r) :=
    ((ha4.continuous_thirdDeriv.comp_continuousOn (hx.mono hsub)).clm_apply
      (hv.mono hsub)).clm_apply continuousOn_const
  have hderiv : ∀ s ∈ Ioo t₀ r,
      HasDerivWithinAt (fun s ↦ hessian f (x s) w) (thirdDeriv f (x s) (v s) w) (Ioi s) s := by
    intro s hs
    have hx_d := hasDerivAt_of_eq_add_integral hv hxv ⟨hs.1, hs.2.trans_le hr.2⟩
    have hf_d : HasFDerivAt (hessian f) (thirdDeriv f (x s)) (x s) := by
      rw [thirdDeriv_def]; exact (ha4.differentiable_hessian (x s)).hasFDerivAt
    have happ := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).hasFDerivAt.comp
      (x s) hf_d
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply] using (happ.comp_hasDerivAt s hx_d).hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1 hh_c
    hderiv (hh'_c.mono (by rw [uIcc_of_le hr.1])).intervalIntegrable
  rw [hftc]; abel

end PotentialRegularityAndFTC

/-! ### Continuity and Measurability of Iterated Interval Integrals -/

section IteratedIntegralTools

private def clampIcc (a b t : ℝ) : ℝ := max a (min b t)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampIcc a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq {a b t : ℝ} (ht : t ∈ Icc a b) : clampIcc a b t = t := by
  rw [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private lemma cont_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} (hg : Continuous g) {S : Set X} {f : X → Y}
    (hf : ContinuousOn f S) : ContinuousOn (fun x ↦ g (f x)) S := hg.comp_continuousOn hf

private lemma cont_add {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Add E]
    [ContinuousAdd E] {S : Set X} {a b : X → E} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) : ContinuousOn (fun x ↦ a x + b x) S := ha.add hb

private lemma cont_sub {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Sub E]
    [ContinuousSub E] {S : Set X} {a b : X → E} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) : ContinuousOn (fun x ↦ a x - b x) S := ha.sub hb

private lemma cont_smul {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [SMul ℝ E]
    [ContinuousConstSMul ℝ E] {S : Set X} (c : ℝ) {a : X → E} (ha : ContinuousOn a S) :
    ContinuousOn (fun x ↦ c • a x) S := ha.const_smul c

private lemma cont2_1 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.1) (Icc a b ×ˢ Icc a b) :=
  hg.comp continuousOn_fst fun _ (h : _ ∈ Icc a b ×ˢ Icc a b) ↦ h.1

private lemma cont2_2 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Icc a b ×ˢ Icc a b) :=
  hg.comp continuousOn_snd fun _ (h : _ ∈ Icc a b ×ˢ Icc a b) ↦ h.2

private lemma cont3_1 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
  hg.comp continuousOn_fst fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) ↦ h.1

private lemma cont3_21 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.2.1) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
  hg.comp (continuous_fst.comp continuous_snd).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) ↦ h.2.1

private lemma cont3_22 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.2.2) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
  hg.comp (continuous_snd.comp continuous_snd).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) ↦ h.2.2

private lemma cont4_21 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ g p.2.1)
      (Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :=
  hg.comp (continuous_fst.comp continuous_snd).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) ↦ h.2.1

private lemma cont4_221 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ g p.2.2.1)
      (Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :=
  hg.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) ↦ h.2.2.1

private lemma cont4_222 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ g p.2.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :=
  hg.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) ↦ h.2.2.2

/-- Continuity on `S` of `x ↦ ∫ s in a..u x, G x s` when `u` maps `S` into `Icc a b`. -/
theorem continuousOn_parametric_intervalIntegral {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set X} {a b : ℝ} (hab : a ≤ b)
    {u : X → ℝ} (hu : ContinuousOn u S) (hu_mem : ∀ x ∈ S, u x ∈ Icc a b)
    {G : X → ℝ → E} (hG : ContinuousOn (fun p : X × ℝ ↦ G p.1 p.2) (S ×ˢ Icc a b)) :
    ContinuousOn (fun x ↦ ∫ s in a..u x, G x s) S := by
  let G' : S → ℝ → E := fun x s ↦ G x.1 (clampIcc a b s)
  have hG'_c : Continuous (Function.uncurry G') :=
    hG.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_clampIcc a b).comp continuous_snd)) fun p ↦ ⟨p.1.2, clampIcc_mem hab p.2⟩
  have hres : Continuous (fun x : S ↦ ∫ s in a..u x.1, G' x s) :=
    (intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := a) hG'_c).comp
      (continuous_id.prodMk hu.domRestrict)
  rw [continuousOn_iff_continuous_domRestrict]
  refine hres.congr fun x ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
  have hux := hu_mem x.1 x.2; rw [uIcc_of_le hux.1] at hs
  simp only [G', clampIcc_eq ⟨hs.1, hs.2.trans hux.2⟩]

/-- Continuity on `Icc a b` of a parametric primitive `r ↦ ∫ s in a..r, G r s`. -/
theorem continuousOn_parametric_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ → E}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun r ↦ ∫ s in a..r, G r s) (Icc a b) :=
  continuousOn_parametric_intervalIntegral hab continuousOn_id (fun _ h ↦ h) hG

/-- Continuity on `Icc a b` of a simple primitive `r ↦ ∫ s in a..r, g s`. -/
theorem continuousOn_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun r ↦ ∫ s in a..r, g s) (Icc a b) :=
  continuousOn_parametric_intervalIntegral_Icc hab (cont2_2 hg)

/-- Continuity on `Icc a b ×ˢ Icc a b` of `(r₁, r₂) ↦ ∫ r₃ in a..r₂, G r₁ r₂ r₃`. -/
theorem continuousOn_parametric_intervalIntegral2_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ → ℝ → E}
    (hG : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ r₃ in a..p.2, G p.1 p.2 r₃) (Icc a b ×ˢ Icc a b) :=
  continuousOn_parametric_intervalIntegral hab continuousOn_snd
    (fun _ (h : _ ∈ Icc a b ×ˢ Icc a b) ↦ h.2)
    (hG.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
      fun _ (hz : _ ∈ (Icc a b ×ˢ Icc a b) ×ˢ Icc a b) ↦ ⟨hz.1.1, hz.1.2, hz.2⟩)

/-- Continuity on `(Icc a b)³` of `(r₁, r₂, r₃) ↦ ∫ r₄ in a..r₃, G r₁ r₂ r₃ r₄`. -/
theorem continuousOn_parametric_intervalIntegral3_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ → ℝ → ℝ → E}
    (hG : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)))) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ∫ r₄ in a..p.2.2, G p.1 p.2.1 p.2.2 r₄)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
  continuousOn_parametric_intervalIntegral hab (continuous_snd.comp continuous_snd).continuousOn
    (fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) ↦ h.2.2)
    (hG.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_fst.comp
      (continuous_snd.comp continuous_fst)).prodMk ((continuous_snd.comp (continuous_snd.comp
        continuous_fst)).prodMk continuous_snd))).continuousOn
      fun _ (hz : _ ∈ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) ×ˢ Icc a b) ↦
        ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2⟩)

/-- Measurability of `ω ↦ ∫ r₁ in a..b, F r₁ ω` under `ContinuousOn` paths on `Icc a b` and
`m`-measurability at each `r₁ ∈ Icc a b`. -/
theorem measurable_intervalIntegral_of_continuousOn_of_measurable {Ω E : Type*}
    {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → Ω → E} (hF_c : ∀ ω, ContinuousOn (fun r ↦ F r ω) (Icc a b))
    (hF_m : ∀ r ∈ Icc a b, Measurable[m] (F r)) :
    Measurable[m] (fun ω ↦ ∫ r in a..b, F r ω) := by
  have hm := measurable_intervalIntegral_of_continuous_of_measurable hab
    (fun ω ↦ (hF_c ω).comp_continuous (continuous_clampIcc a b) (clampIcc_mem hab))
    (fun r _ ↦ hF_m (clampIcc a b r) (clampIcc_mem hab r))
  have heq : (fun ω ↦ ∫ t in a..b, ((fun r ↦ F r ω) ∘ clampIcc a b) t) =
      fun ω ↦ ∫ r in a..b, F r ω := by
    ext ω; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hab] at hr; simp only [Function.comp_apply, clampIcc_eq hr]
  rwa [heq] at hm

/-- Measurability of double iterated integrals over `[a, b]` relative to a sub-σ-algebra `m`. -/
theorem measurable_iteratedIntegral2_of_continuousOn_of_measurable {Ω E : Type*}
    {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → Ω → E}
    (hF_c : ∀ ω, ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2 ω) (Icc a b ×ˢ Icc a b))
    (hF_m : ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, Measurable[m] (F r₁ r₂)) :
    Measurable[m] (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, F r₁ r₂ ω) :=
  measurable_intervalIntegral_of_continuousOn_of_measurable hab
    (fun ω ↦ continuousOn_parametric_intervalIntegral_Icc hab (hF_c ω)) fun r₁ hr₁ ↦
      measurable_intervalIntegral_of_continuousOn_of_measurable hr₁.1
        (fun ω ↦ (hF_c ω).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ (hr₂ : _ ∈ Icc a r₁) ↦ ⟨hr₁, hr₂.1, hr₂.2.trans hr₁.2⟩)
        fun r₂ hr₂ ↦ hF_m r₁ hr₁ r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩

/-- Measurability of triple iterated integrals over `[a, b]` relative to a sub-σ-algebra `m`. -/
theorem measurable_iteratedIntegral3_of_continuousOn_of_measurable {Ω E : Type*}
    {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ → Ω → E} (hF_c : ∀ ω, ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2 ω) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)))
    (hF_m : ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, ∀ r₃ ∈ Icc a b, Measurable[m] (F r₁ r₂ r₃)) :
    Measurable[m] (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, F r₁ r₂ r₃ ω) :=
  measurable_iteratedIntegral2_of_continuousOn_of_measurable hab
    (fun ω ↦ continuousOn_parametric_intervalIntegral2_Icc hab
      (G := fun r₁ r₂ r₃ ↦ F r₁ r₂ r₃ ω) (hF_c ω))
    fun r₁ hr₁ r₂ hr₂ ↦ measurable_intervalIntegral_of_continuousOn_of_measurable hr₂.1
      (fun ω ↦ (hF_c ω).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun _ (hr₃ : _ ∈ Icc a r₂) ↦ ⟨hr₁, hr₂, hr₃.1, hr₃.2.trans hr₂.2⟩)
      fun r₃ hr₃ ↦ hF_m r₁ hr₁ r₂ hr₂ r₃ ⟨hr₃.1, hr₃.2.trans hr₂.2⟩

/-- Measurability of quadruple iterated integrals over `[a, b]` relative to a sub-σ-algebra
`m`. -/
theorem measurable_iteratedIntegral4_of_continuousOn_of_measurable {Ω E : Type*}
    {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ → ℝ → Ω → E} (hF_c : ∀ ω, ContinuousOn
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2 ω)
      (Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))))
    (hF_m : ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, ∀ r₃ ∈ Icc a b, ∀ r₄ ∈ Icc a b,
      Measurable[m] (F r₁ r₂ r₃ r₄)) :
    Measurable[m] (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃,
      F r₁ r₂ r₃ r₄ ω) :=
  measurable_iteratedIntegral3_of_continuousOn_of_measurable hab
    (fun ω ↦ continuousOn_parametric_intervalIntegral3_Icc hab
      (G := fun r₁ r₂ r₃ r₄ ↦ F r₁ r₂ r₃ r₄ ω) (hF_c ω)) fun r₁ hr₁ r₂ hr₂ r₃ hr₃ ↦
      measurable_intervalIntegral_of_continuousOn_of_measurable hr₃.1
        (fun ω ↦ (hF_c ω).comp (continuousOn_const.prodMk (continuousOn_const.prodMk
          (continuousOn_const.prodMk continuousOn_id)))
          fun _ (hr₄ : _ ∈ Icc a r₃) ↦ ⟨hr₁, hr₂, hr₃, hr₄.1, hr₄.2.trans hr₃.2⟩)
        fun r₄ hr₄ ↦ hF_m r₁ hr₁ r₂ hr₂ r₃ hr₃ r₄ ⟨hr₄.1, hr₄.2.trans hr₃.2⟩

end IteratedIntegralTools

/-! ### Shifted ULD Integral Equations and Deterministic Polynomial Time Integrals -/

section ShiftedULDAndPoly

/-- Shifted position integral equation on `[t₀, r] ⊆ [0, T]` for `SolvesULD`. -/
theorem SolvesULD.pos_sub_eq {Ω : Type*} {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v) {t₀ r : ℝ} (ht₀ : 0 ≤ t₀) (hr₀ : t₀ ≤ r) (hrT : r ≤ T)
    (ω : Ω) : x r ω = x t₀ ω + ∫ s in t₀..r, v s ω := by
  rcases (solvesULD_iff.mp hsol) with ⟨_, hv_c, heq⟩
  have hiv1 : IntervalIntegrable (fun s ↦ v s ω) volume 0 t₀ :=
    continuousOn.intervalIntegrable_Icc (hv_c ω) ⟨ht₀, hr₀.trans hrT⟩
  have hiv2 : IntervalIntegrable (fun s ↦ v s ω) volume t₀ r :=
    ((hv_c ω).mono (by rw [uIcc_of_le hr₀]; exact Icc_subset_Icc ht₀ hrT)).intervalIntegrable
  rw [(heq ω r ⟨ht₀.trans hr₀, hrT⟩).1, (heq ω t₀ ⟨ht₀, hr₀.trans hrT⟩).1,
    ← intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2]; abel

/-- Shifted momentum integral equation on `[t₀, r] ⊆ [0, T]` for `SolvesULD` under `(A.2)`. -/
theorem SolvesULD.vel_sub_eq {Ω : Type*} {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    {t₀ r : ℝ} (ht₀ : 0 ≤ t₀) (hr₀ : t₀ ≤ r) (hrT : r ≤ T) (ω : Ω) :
    v r ω = v t₀ ω - γ • (∫ s in t₀..r, v s ω) -
      u • (∫ s in t₀..r, gradient f (x s ω)) + langevinSigma γ u • (W r ω - W t₀ ω) := by
  rcases (solvesULD_iff.mp hsol) with ⟨hx_c, hv_c, heq⟩
  have hg_c := ha2.continuous_gradient.comp_continuousOn (hx_c ω)
  have hiv1 : IntervalIntegrable (fun s ↦ v s ω) volume 0 t₀ :=
    continuousOn.intervalIntegrable_Icc (hv_c ω) ⟨ht₀, hr₀.trans hrT⟩
  have hiv2 : IntervalIntegrable (fun s ↦ v s ω) volume t₀ r :=
    ((hv_c ω).mono (by rw [uIcc_of_le hr₀]; exact Icc_subset_Icc ht₀ hrT)).intervalIntegrable
  have hig1 : IntervalIntegrable (fun s ↦ gradient f (x s ω)) volume 0 t₀ :=
    continuousOn.intervalIntegrable_Icc hg_c ⟨ht₀, hr₀.trans hrT⟩
  have hig2 : IntervalIntegrable (fun s ↦ gradient f (x s ω)) volume t₀ r :=
    (hg_c.mono (by rw [uIcc_of_le hr₀]; exact Icc_subset_Icc ht₀ hrT)).intervalIntegrable
  rw [(heq ω r ⟨ht₀.trans hr₀, hrT⟩).2, (heq ω t₀ ⟨ht₀, hr₀.trans hrT⟩).2,
    ← intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2,
    ← intervalIntegral.integral_add_adjacent_intervals hig1 hig2, langevinSigma_def]; module

/-- Deterministic double integral of a constant vector:
`∫ r₁ in t₀..t₁, ∫ _ in t₀..r₁, c = ((1 / 2) * (t₁ - t₀) ^ 2) • c`. -/
theorem integral_integral_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (t₀ t₁ : ℝ) (c : E) :
    (∫ r₁ in t₀..t₁, ∫ _ in t₀..r₁, c) = ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • c := by
  simp_rw [intervalIntegral.integral_const, intervalIntegral.integral_smul_const]
  congr 1
  have hd : ∀ r ∈ uIcc t₀ t₁, HasDerivAt (fun x : ℝ ↦ (x - t₀) ^ 2 / 2) (r - t₀) r :=
    fun r _ ↦ ((((hasDerivAt_id r).sub_const t₀).pow 2).div_const 2).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable t₀ t₁)]; ring

/-- Deterministic triple integral of a constant vector:
`∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ _ in t₀..r₂, c = ((1 / 6) * (t₁ - t₀) ^ 3) • c`. -/
theorem integral_integral_integral_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (t₀ t₁ : ℝ) (c : E) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ _ in t₀..r₂, c) = ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • c := by
  simp_rw [integral_integral_const, intervalIntegral.integral_smul_const]; congr 1
  have hd : ∀ r ∈ uIcc t₀ t₁,
      HasDerivAt (fun x : ℝ ↦ (1 / 6 : ℝ) * (x - t₀) ^ 3) ((1 / 2 : ℝ) * (r - t₀) ^ 2) r :=
    fun r _ ↦ ((((hasDerivAt_id r).sub_const t₀).pow 3).const_mul (1 / 6 : ℝ)).congr_deriv
      (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop :
    Continuous fun r : ℝ ↦ (1 / 2 : ℝ) * (r - t₀) ^ 2).intervalIntegrable t₀ t₁)]; ring

/-- Deterministic double integral of `(r₂ - t₀) • c`:
`∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (r₂ - t₀) • c = ((1 / 6) * (t₁ - t₀) ^ 3) • c`. -/
theorem integral_integral_sub_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (t₀ t₁ : ℝ) (c : E) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (r₂ - t₀) • c) = ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • c := by
  have heq : (fun r₂ : ℝ ↦ (r₂ - t₀) • c) = fun r₂ ↦ ∫ _ in t₀..r₂, c := by
    ext r₂; rw [intervalIntegral.integral_const]
  simp_rw [heq, integral_integral_const]
  have heq2 : (fun r₁ : ℝ ↦ ((1 / 2 : ℝ) * (r₁ - t₀) ^ 2) • c) =
      fun r₁ ↦ ∫ r₂ in t₀..r₁, ∫ _ in t₀..r₂, c := by ext r₁; rw [integral_integral_const]
  rw [heq2, integral_integral_integral_const]

end ShiftedULDAndPoly

/-! ### ULD Remainder Definitions (`eq:ULD_position/momentum_remainder_expansion_1..3`) -/

section Remainders

variable {d : ℕ}

/-- First-order ULD position remainder `R_x^{(1)}` (`eq:ULD_position_remainder_expansion_1`). -/
def uldRemX1 (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(γ • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, v r₂)) -
    u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, gradient f (x r₂))

theorem uldRemX1_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : uldRemX1 f γ u t₀ t₁ x v =
      -(γ • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, v r₂)) -
        u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, gradient f (x r₂)) := by rw [uldRemX1]

/-- Second-order ULD position remainder `R_x^{(2)}` (`eq:ULD_position_remainder_expansion_2`),
using the repaired inner upper limit `r₂` in place of the manuscript misprint `t_{n+1}`. -/
def uldRemX2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃) +
    (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x r₃)) -
    u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, hessian f (x r₃) (v r₃))

theorem uldRemX2_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : uldRemX2 f γ u t₀ t₁ x v =
      γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃) +
        (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x r₃)) -
        u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, hessian f (x r₃) (v r₃)) := by
  rw [uldRemX2]

/-- Third-order ULD position remainder `R_x^{(3)}` (`eq:ULD_position_remainder_expansion_3`). -/
def uldRemX3 (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let iv := ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v r₄;
  let ig := ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, gradient f (x r₄);
  -(γ • (γ ^ 2 • iv - u • hessian f (x t₀) iv)) - u • (γ ^ 2 • ig - u • hessian f (x t₀) ig) +
    (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
      hessian f (x r₄) (v r₄)) -
    u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
      thirdDeriv f (x r₄) (v r₄) (v r₃))

theorem uldRemX3_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : uldRemX3 f γ u t₀ t₁ x v =
      -(γ • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v r₄) -
        u • hessian f (x t₀)
          (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v r₄))) -
        u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
            gradient f (x r₄)) -
          u • hessian f (x t₀) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
            ∫ r₄ in t₀..r₃, gradient f (x r₄))) +
        (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          hessian f (x r₄) (v r₄)) -
        u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          thirdDeriv f (x r₄) (v r₄) (v r₃)) := by rw [uldRemX3]

/-- First-order ULD momentum remainder `R_v^{(1)}` (`eq:ULD_momentum_remainder_expansion_1`). -/
def uldRemV1 (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, v r₂) +
    (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, gradient f (x r₂)) -
    u • (∫ r₁ in t₀..t₁, gradient f (x r₁) - gradient f (x t₀))

theorem uldRemV1_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : uldRemV1 f γ u t₀ t₁ x v =
      γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, v r₂) +
        (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, gradient f (x r₂)) -
        u • (∫ r₁ in t₀..t₁, gradient f (x r₁) - gradient f (x t₀)) := by rw [uldRemV1]

/-- Second-order ULD momentum remainder `R_v^{(2)}` (`eq:ULD_momentum_remainder_expansion_2`). -/
def uldRemV2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let iv := ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃;
  let ig := ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x r₃);
  -(γ • (γ ^ 2 • iv - u • hessian f (x t₀) iv)) - u • (γ ^ 2 • ig - u • hessian f (x t₀) ig) +
    (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, hessian f (x r₃) (v r₃)) -
    u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, hessian f (x r₂) (v r₂) - hessian f (x t₀) (v r₂))

theorem uldRemV2_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : uldRemV2 f γ u t₀ t₁ x v =
      -(γ • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃) -
        u • hessian f (x t₀) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃))) -
        u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x r₃)) -
          u • hessian f (x t₀)
            (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x r₃))) +
        (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, hessian f (x r₃) (v r₃)) -
        u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁,
          hessian f (x r₂) (v r₂) - hessian f (x t₀) (v r₂)) := by rw [uldRemV2]

/-- Third-order ULD momentum remainder `R_v^{(3)}` (`eq:ULD_momentum_remainder_expansion_3`). -/
def uldRemV3 (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let iv := ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v r₄
  let ig := ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, gradient f (x r₄)
  let ihv :=
    ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, hessian f (x r₄) (v r₄)
  γ ^ 2 • (γ ^ 2 • iv - (2 * u) • hessian f (x t₀) iv) +
    (γ * u) • (γ ^ 2 • ig - (2 * u) • hessian f (x t₀) ig) -
    u • (γ ^ 2 • ihv - u • hessian f (x t₀) ihv) +
    (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
      thirdDeriv f (x r₄) (v r₄) (v r₃)) +
    (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
      thirdDeriv f (x t₀) (v r₄) (v r₂)) +
    u ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
      thirdDeriv f (x t₀) (gradient f (x r₄)) (v r₂)) +
    (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
      thirdDeriv f (x t₀) (v r₃) ((r₂ - t₀) • v t₀)) +
    u ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
      thirdDeriv f (x t₀) (gradient f (x r₃)) ((r₂ - t₀) • v t₀)) -
    u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
      thirdDeriv f (x r₃) (v r₃) (v r₂) - thirdDeriv f (x t₀) (v r₃) (v r₂))

theorem uldRemV3_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (x v : ℝ → EuclideanSpace ℝ (Fin d)) : uldRemV3 f γ u t₀ t₁ x v =
      γ ^ 2 • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v r₄) -
        (2 * u) • hessian f (x t₀)
          (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v r₄)) +
        (γ * u) • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
            gradient f (x r₄)) -
          (2 * u) • hessian f (x t₀) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
            ∫ r₄ in t₀..r₃, gradient f (x r₄))) -
        u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
            hessian f (x r₄) (v r₄)) -
          u • hessian f (x t₀) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
            ∫ r₄ in t₀..r₃, hessian f (x r₄) (v r₄))) +
        (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          thirdDeriv f (x r₄) (v r₄) (v r₃)) +
        (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          thirdDeriv f (x t₀) (v r₄) (v r₂)) +
        u ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          thirdDeriv f (x t₀) (gradient f (x r₄)) (v r₂)) +
        (γ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
          thirdDeriv f (x t₀) (v r₃) ((r₂ - t₀) • v t₀)) +
        u ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
          thirdDeriv f (x t₀) (gradient f (x r₃)) ((r₂ - t₀) • v t₀)) -
        u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
          thirdDeriv f (x r₃) (v r₃) (v r₂) - thirdDeriv f (x t₀) (v r₃) (v r₂)) := by
  rw [uldRemV3]

end Remainders

end Papers.arxiv_2508_16485

end
